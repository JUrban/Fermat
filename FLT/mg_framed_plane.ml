(* ========================================================================= *)
(* The determinant of an endomorphism on a plane with a frame.               *)
(*                                                                           *)
(* General linear algebra for the determinant of a Frobenius element on the  *)
(* eigenplane of a newform.                                                  *)
(*                                                                           *)
(* 1. Tools: the clauses of an endomorphism of a module; composition.        *)
(* 2. MODULE_DET_FRAMED_PLANE. Let (H,e) be a vector space with a basis of   *)
(*    size 2 over a field, with endomorphisms pj (a projection), th (an      *)
(*    involution with x = pj x + th (pj (th x))), ma, mb, mc, md (commuting  *)
(*    with pj) and rr with rr pj = ma pj + th mc pj and rr th pj = mb pj +   *)
(*    th md pj. If ma md = mb mc + q for a scalar q, then the determinant of *)
(*    rr is q. (Proof: a nonzero w0 in the image of pj and w1 = th w0 form a *)
(*    basis; ma, .., md act on w0 by scalars; in this basis rr has the       *)
(*    matrix of these scalars.)                                              *)
(* 3. MODULE_BASIS_PAIR_FRAME. A module (G,e) with a basis {b0,b1} of two    *)
(*    elements over a ring r has such a frame: pj x = (c0 x) b0 and th x =   *)
(*    (c1 x) b0 + (c0 x) b1 for the coordinates c0, c1; they are linear over *)
(*    r, and a linear rho with rho b0 = a b0 + c b1, rho b1 = b b0 + d b1    *)
(*    satisfies rho pj = a pj + th c pj and rho th pj = b pj + th d pj.      *)
(* 4. BASE_CHANGE_FRAMED_EIGENPLANE_DET. Let (V,vs) be a module over kf that *)
(*    is also a module (V,act) over a ring hk of kf-linear endomorphisms     *)
(*    containing the scalars, with a basis {b0,b1} over hk, and rho linear   *)
(*    over kf and hk with matrix (a,b;c,d) over hk whose determinant acts as *)
(*    the scalar q0 of kf. In the base change of V to a field lf over kf,    *)
(*    if a common eigenspace of elements of hk is a plane, then the          *)
(*    determinant of the base change of rho on it is the image of q0.        *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "FLT/galrep.ml";;
needs "Multivariate/complex_ring.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Library/dickson.ml";;
needs "FLT/moduleendeigen.ml";;
needs "FLT/dvrstackedbasis.ml";;
needs "FLT/mg_e_jzero1.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_eigenplane_lin.ml";;

let mg_framed_plane_saved_interface = !the_interface;;
let mg_framed_plane_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Simplification with the named assumptions only: the assumptions with the  *)
(* labels ls and the theorems ths are the rewrite rules. It is SIMP_TAC with *)
(* side conditions solved to the depth 8 (SIMP_TAC stops at 3: a chain of    *)
(* four closure conditions is not solved by it).                             *)
(* ------------------------------------------------------------------------- *)

let MG_LSIMP_TAC (ls:string list) (ths:thm list) : tactic =
  fun (asl,w) ->
    let named l =
      try assoc l asl
      with Failure _ -> failwith("MG_LSIMP_TAC: no assumption " ^ l) in
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 8
              (ths @ map named ls)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The instance at the terms tms of the assumption with the label l, a       *)
(* universally quantified implication: its antecedent is proved by           *)
(* MG_LSIMP_TAC ls, and the consequent goes to ttac. The free variables of   *)
(* the instance are then fixed, so that it is a rigid rewrite rule.          *)
(* ------------------------------------------------------------------------- *)

let MG_INST_THEN (l:string) (tms:term list) (ls:string list)
                 (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    let th =
      try assoc l asl
      with Failure _ -> failwith("MG_INST_THEN: no assumption " ^ l) in
    let ith = ISPECL tms th in
    if is_imp(concl ith) then
      let ant = lhand(concl ith) in
      let ath =
        try TAC_PROOF((asl,ant),MG_LSIMP_TAC ls [])
        with Failure _ ->
          failwith("MG_INST_THEN: antecedent of " ^ l ^ " not proved") in
      ttac (MP ith ath) (asl,w)
    else ttac ith (asl,w);;

(* ------------------------------------------------------------------------- *)
(* 1. Tools.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_CLAUSES = prove
 (`!r (H:B group) (e:A->B->B) u.
        module_homomorphism r ((H,e),(H,e)) u
        ==> (!x. x IN group_carrier H ==> u x IN group_carrier H) /\
            (!x y. x IN group_carrier H /\ y IN group_carrier H
                   ==> u (group_mul H x y) = group_mul H (u x) (u y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier H
                   ==> u (e a x) = e a (u x)) /\
            u (group_id H) = group_id H`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_ENDOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) u v.
        module_homomorphism r (M,M) u /\ module_homomorphism r (M,M) v
        ==> module_homomorphism r (M,M) (\x. v (u x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `M:B group#(A->B->B)`; `u:B->B`; `v:B->B`]
   MODULE_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF]);;

(* The clauses of the endomorphism with the label l, under the labels pi,   *)
(* pm, ps, pz for the prefix p.                                              *)

let MG_ENDO_CLAUSES_TAC (l:string) (p:string) : tactic =
  USE_THEN l (fun th ->
    let c = MATCH_MP MODULE_ENDOMORPHISM_CLAUSES th in
    LABEL_TAC (p^"i") (CONJUNCT1 c) THEN
    LABEL_TAC (p^"m") (CONJUNCT1(CONJUNCT2 c)) THEN
    LABEL_TAC (p^"s") (CONJUNCT1(CONJUNCT2(CONJUNCT2 c))) THEN
    LABEL_TAC (p^"z") (CONJUNCT2(CONJUNCT2(CONJUNCT2 c))));;

(* ------------------------------------------------------------------------- *)
(* 2. The determinant on a plane with a frame.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_DET_FRAMED_PLANE = prove
 (`!(r:A ring) (H:B group) (e:A->B->B) c pj th ma mb mc md rr q.
        field r /\ module r (H,e) /\
        c HAS_SIZE 2 /\ module_basis r (H,e) c /\
        module_homomorphism r ((H,e),(H,e)) rr /\
        module_homomorphism r ((H,e),(H,e)) pj /\
        module_homomorphism r ((H,e),(H,e)) th /\
        module_homomorphism r ((H,e),(H,e)) ma /\
        module_homomorphism r ((H,e),(H,e)) mb /\
        module_homomorphism r ((H,e),(H,e)) mc /\
        module_homomorphism r ((H,e),(H,e)) md /\
        (!w. w IN group_carrier H
             ==> pj (pj w) = pj w /\ th (th w) = w /\
                 group_mul H (pj w) (th (pj (th w))) = w) /\
        (!w. w IN group_carrier H
             ==> ma (pj w) = pj (ma w) /\ mb (pj w) = pj (mb w) /\
                 mc (pj w) = pj (mc w) /\ md (pj w) = pj (md w)) /\
        (!w. w IN group_carrier H
             ==> rr (pj w) = group_mul H (ma (pj w)) (th (mc (pj w))) /\
                 rr (th (pj w)) =
                 group_mul H (mb (pj w)) (th (md (pj w)))) /\
        q IN ring_carrier r /\
        (!w. w IN group_carrier H
             ==> ma (md w) = group_mul H (mb (mc w)) (e q w))
        ==> module_det r (H,e) rr = q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fr mh csz cb rh ph thh mah mbh mch mdh idem comm frob qin drel" THEN
  USE_THEN "mh" (fun th ->
    LABEL_TAC "ab" (MATCH_MP MODULE_IMP_ABELIAN_GROUP th) THEN
    LABEL_TAC "sm" (MATCH_MP MODULE_SMUL th) THEN
    LABEL_TAC "sid" (MATCH_MP MODULE_SMUL_ID th)) THEN
  MAP_EVERY (fun (l,p) -> MG_ENDO_CLAUSES_TAC l p)
   ["rh","r"; "ph","p"; "thh","t"; "mah","a"; "mbh","b"; "mch","c";
    "mdh","d"] THEN
  (* A point x0 with pj x0 nonzero: otherwise the plane is trivial. *)
  SUBGOAL_THEN `?x0:B. x0 IN group_carrier H /\ ~(pj x0 = group_id H)`
  (X_CHOOSE_THEN `x0:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "x0in") (LABEL_TAC "x0nz"))) THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "allz" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`]) THEN
    SUBGOAL_THEN `!w:B. w IN group_carrier H ==> w = group_id H`
    (LABEL_TAC "triv") THENL
     [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      USE_THEN "idem" (fun th -> GEN_REWRITE_TAC LAND_CONV
       [GSYM(CONJUNCT2(CONJUNCT2(MATCH_MP th
          (ASSUME `(w:B) IN group_carrier H`))))]) THEN
      SUBGOAL_THEN
       `(pj:B->B) w = group_id H /\ pj ((th:B->B) w) = group_id H`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN USE_THEN "allz" MATCH_MP_TAC THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "ti" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MG_LSIMP_TAC ["tz"] [GROUP_MUL_LID; GROUP_ID];
      ALL_TAC] THEN
    USE_THEN "csz" (MP_TAC o CONV_RULE HAS_SIZE_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B` (X_CHOOSE_THEN `u1:B`
     (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC))) THEN
    REWRITE_TAC[] THEN
    USE_THEN "cb" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `group_id (H:B group)` THEN CONJ_TAC THENL
     [USE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "triv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* w0 = pj x0 and w1 = th w0. *)
  SUBGOAL_THEN
   `?w0 w1:B. w0 IN group_carrier H /\ w1 IN group_carrier H /\
              ~(w0 = group_id H) /\ pj w0 = w0 /\ th w0 = w1 /\
              th w1 = w0 /\ pj w1 = group_id H`
  (X_CHOOSE_THEN `w0:B` (X_CHOOSE_THEN `w1:B`
    (DESTRUCT_TAC "w0in w1in w0nz pw0 tw0 tw1 pw1"))) THENL
   [MAP_EVERY EXISTS_TAC [`(pj:B->B) x0`; `(th:B->B) (pj (x0:B))`] THEN
    SUBGOAL_THEN `(pj:B->B) x0 IN group_carrier H` (LABEL_TAC "m1") THENL
     [USE_THEN "pi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(th:B->B) (pj (x0:B)) IN group_carrier H`
    (LABEL_TAC "m2") THENL
     [USE_THEN "ti" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(pj:B->B) (th (pj (x0:B))) IN group_carrier H`
    (LABEL_TAC "m3") THENL
     [USE_THEN "pi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "idem" (fun idem ->
      let i0 = MATCH_MP idem (ASSUME `(x0:B) IN group_carrier H`)
      and i1 = MATCH_MP idem (ASSUME `(pj:B->B) x0 IN group_carrier H`)
      and i2 = MATCH_MP idem
                (ASSUME `(th:B->B) (pj (x0:B)) IN group_carrier H`) in
      let e1 = CONJUNCT1 i0 and e2 = CONJUNCT1(CONJUNCT2 i1) in
      let e3 = REWRITE_RULE[e2; e1] (CONJUNCT2(CONJUNCT2 i2)) in
      ASM_REWRITE_TAC[e1; e2] THEN MP_TAC e3) THEN
    MP_TAC(ISPECL
     [`H:B group`; `(pj:B->B) (th (pj (x0:B)))`; `(th:B->B) (pj (x0:B))`]
     GROUP_LID_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* {w0,w1} is a basis. *)
  SUBGOAL_THEN `~(w1:B = w0)` (LABEL_TAC "w10") THENL
   [DISCH_THEN(MP_TAC o AP_TERM `pj:B->B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_independent r (H,e:A->B->B) {w1,w0}`
  (LABEL_TAC "ind") THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_PAIR THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mh" (fun th -> USE_THEN "w0in" (fun th' ->
      REWRITE_TAC[MATCH_MP MODULE_SPAN_SING (CONJ th th')])) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "eq"))) THEN
    SUBGOAL_THEN `w1:B = group_id H` (LABEL_TAC "w1z") THENL
     [USE_THEN "pw1" (SUBST1_TAC o SYM) THEN
      USE_THEN "eq" (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
      MG_LSIMP_TAC ["ps"; "pw0"; "w0in"; "ain"; "eq"] [];
      ALL_TAC] THEN
    USE_THEN "w0nz" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "tw1" (SUBST1_TAC o SYM) THEN
    USE_THEN "w1z" SUBST1_TAC THEN USE_THEN "tz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `module_basis r (H,e:A->B->B) {w0,w1}`
  (LABEL_TAC "wb") THENL
   [SUBGOAL_THEN `{w0:B,w1} = {w1,w0}` SUBST1_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_INDEPENDENT_CARD_EQ_DIMENSION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "fr" (fun f -> USE_THEN "mh" (fun m ->
        REWRITE_TAC[MATCH_MP FINITELY_GENERATED_MODULE_FINITE_BASIS
                     (CONJ f m)])) THEN
      EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "csz" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]);
      MP_TAC(ISPECL
       [`r:A ring`; `H:B group`; `e:A->B->B`; `c:B->bool`; `2`]
       MODULE_DIMENSION_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MG_LSIMP_TAC ["w10"]
       [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
        NOT_IN_EMPTY; ARITH]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:B group`; `e:A->B->B`; `w0:B`; `w1:B`]
    MODULE_BASIS_DOUBLETON_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->A` (X_CHOOSE_THEN `c1:B->A`
    (LABEL_TAC "cexp" o CONJUNCT1))) THEN
  (* An operator that maps H to H and commutes with pj at w0 acts on w0 *)
  (* by a scalar.                                                        *)
  SUBGOAL_THEN
   `!m:B->B. (!x. x IN group_carrier H ==> m x IN group_carrier H) /\
             m (pj w0) = pj (m (w0:B))
             ==> ?a:A. a IN ring_carrier r /\ m w0 = e a w0`
  (LABEL_TAC "eig") THENL
   [X_GEN_TAC `m:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mi") (LABEL_TAC "mp")) THEN
    SUBGOAL_THEN `(m:B->B) w0 IN group_carrier H` (LABEL_TAC "mw") THENL
     [USE_THEN "mi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cexp" (MP_TAC o SPEC `(m:B->B) w0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `al = (c0:B->A) ((m:B->B) w0)` THEN
    ABBREV_TAC `be = (c1:B->A) ((m:B->B) w0)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "alin") (CONJUNCTS_THEN2
     (LABEL_TAC "bein") (LABEL_TAC "mexp"))) THEN
    EXISTS_TAC `al:A` THEN CONJ_TAC THENL
     [USE_THEN "alin" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(pj:B->B) ((m:B->B) w0) = m w0` MP_TAC THENL
     [USE_THEN "mp" (SUBST1_TAC o SYM) THEN
      USE_THEN "pw0" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "mexp" (fun th -> GEN_REWRITE_TAC
      (BINOP_CONV o ONCE_DEPTH_CONV) [th]) THEN
    SUBGOAL_THEN
     `(pj:B->B) (group_mul H (e (al:A) w0) (e be (w1:B))) = e al w0`
    SUBST1_TAC THENL
     [MG_LSIMP_TAC
       ["pm"; "ps"; "pw0"; "pw1"; "alin"; "bein"; "w0in"; "w1in"; "sm";
        "sid"] [GROUP_MUL_RID];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  USE_THEN "comm" (fun th ->
    let cw = MATCH_MP th (ASSUME `(w0:B) IN group_carrier H`) in
    let k1 = CONJUNCT1 cw and k2 = CONJUNCT1(CONJUNCT2 cw)
    and k3 = CONJUNCT1(CONJUNCT2(CONJUNCT2 cw))
    and k4 = CONJUNCT2(CONJUNCT2(CONJUNCT2 cw)) in
    USE_THEN "eig" (fun eig ->
      MAP_EVERY (fun (l,k,m,v,la,le) ->
        USE_THEN l (fun mi ->
          X_CHOOSE_THEN v (CONJUNCTS_THEN2 (LABEL_TAC la) (LABEL_TAC le))
            (MP (SPEC m eig) (CONJ mi k))))
       ["ai",k1,`ma:B->B`,`al:A`,"alin","mal";
        "bi",k2,`mb:B->B`,`be:A`,"bein","mbe";
        "ci",k3,`mc:B->B`,`ga:A`,"gain","mga";
        "di",k4,`md:B->B`,`de:A`,"dein","mde"])) THEN
  (* The matrix of rr in the basis {w0,w1}. *)
  SUBGOAL_THEN
   `(rr:B->B) w0 = group_mul H (e (al:A) w0) (e ga w1) /\
    rr w1 = group_mul H (e be w0) (e de w1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rw0") (LABEL_TAC "rw1")) THENL
   [USE_THEN "frob" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(w0:B) IN group_carrier H`))) THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["pw0"; "tw0"; "mal"; "mbe"; "mga"; "mde"] THEN
    MG_LSIMP_TAC ["ts"; "tw0"; "gain"; "dein"; "w0in"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (de:A) al = ring_add r (ring_mul r ga be) q`
  (LABEL_TAC "sc") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `H:B group`; `e:A->B->B`; `ring_mul r (de:A) al`;
      `ring_add r (ring_mul r (ga:A) be) q`; `w0:B`]
     MODULE_SMUL_RCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "mh" (fun th -> MG_LSIMP_TAC
     ["fr"; "mh"; "alin"; "bein"; "gain"; "dein"; "qin"; "w0in"; "w0nz";
      "sm"]
     [RING_MUL; RING_ADD; MATCH_MP MODULE_MUL_SMUL th;
      MATCH_MP MODULE_ADD_SMUL th]) THEN
    USE_THEN "drel" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(w0:B) IN group_carrier H`))) THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mde"; "mga"] THEN
    MG_LSIMP_TAC ["as"; "bs"; "mal"; "mbe"; "dein"; "gain"; "w0in"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B. f w0 IN group_carrier H /\ f w1 IN group_carrier H
             ==> group_sum H {w0,w1} f = group_mul H (f w0) (f w1)`
  (LABEL_TAC "sum2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_DOUBLETON THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(H:B group,e:A->B->B)`; `rr:B->B`; `{w0:B,w1}`;
    `\(y:B) (z:B). if y = w0 then (if z = w0 then (al:A) else ga)
                   else (if z = w0 then be else de)`]
   MODULE_DET_BASIS) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]);
      ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      CONJ_TAC THEN
      W(fun (_,w) -> REMOVE_THEN "sum2" (MP_TAC o SPEC (rand(rand w)))) THEN
      ASM_REWRITE_TAC[] THEN
      (ANTS_TAC THENL
        [MG_LSIMP_TAC
          ["sm"; "w0in"; "w1in"; "alin"; "bein"; "gain"; "dein"] [];
         DISCH_THEN(ACCEPT_TAC o SYM)])];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(y:B) (z:B). if y = w0 then (if z = w0 then (al:A) else ga)
                   else (if z = w0 then be else de)`;
    `w0:B`; `w1:B`] RING_DET_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (al:A) de = ring_add r (ring_mul r ga be) q`
  SUBST1_TAC THENL
   [USE_THEN "sc" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r x q) x = q:A`) THEN
  MG_LSIMP_TAC ["gain"; "bein"; "qin"] [RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* 3. The frame of a module with a basis of two elements.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_FRAME = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) b0 b1.
        module r (G,e) /\ ~(b0 = b1) /\ module_basis r (G,e) {b0,b1}
        ==> ?pj th.
              module_homomorphism r ((G,e),(G,e)) pj /\
              module_homomorphism r ((G,e),(G,e)) th /\
              (!x. x IN group_carrier G
                   ==> pj (pj x) = pj x /\ th (th x) = x /\
                       group_mul G (pj x) (th (pj (th x))) = x) /\
              (!rho a b c d.
                   module_homomorphism r ((G,e),(G,e)) rho /\
                   a IN ring_carrier r /\ b IN ring_carrier r /\
                   c IN ring_carrier r /\ d IN ring_carrier r /\
                   rho b0 = group_mul G (e a b0) (e c b1) /\
                   rho b1 = group_mul G (e b b0) (e d b1)
                   ==> !x. x IN group_carrier G
                           ==> rho (pj x) =
                               group_mul G (e a (pj x))
                                           (th (e c (pj x))) /\
                               rho (th (pj x)) =
                               group_mul G (e b (pj x))
                                           (th (e d (pj x))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg b01 bas" THEN
  USE_THEN "mg" (fun th ->
    LABEL_TAC "ab" (MATCH_MP MODULE_IMP_ABELIAN_GROUP th) THEN
    LABEL_TAC "sm" (MATCH_MP MODULE_SMUL th) THEN
    LABEL_TAC "smm" (MATCH_MP MODULE_SMUL_MUL th) THEN
    LABEL_TAC "sadd" (MATCH_MP MODULE_ADD_SMUL th) THEN
    LABEL_TAC "smul" (MATCH_MP MODULE_MUL_SMUL th) THEN
    LABEL_TAC "s0" (MATCH_MP MODULE_0_SMUL th) THEN
    LABEL_TAC "ssym" (MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0in") (LABEL_TAC "b1in")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_DOUBLETON_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->A` (X_CHOOSE_THEN `c1:B->A`
    (DESTRUCT_TAC "cexp cadd csm cval"))) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> (c0:B->A) x IN ring_carrier r /\
              (c1:B->A) x IN ring_carrier r`
  (LABEL_TAC "cin") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "cexp" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(x:B) IN group_carrier G`)]);
    ALL_TAC] THEN
  (* The coordinates of the multiples of b0 and of b1. *)
  SUBGOAL_THEN
   `(!u:A. u IN ring_carrier r
           ==> (c0:B->A) ((e:A->B->B) u b0) = u /\
               (c1:B->A) (e u b0) = ring_0 r) /\
    (!u:A. u IN ring_carrier r
           ==> (c0:B->A) (e u b1) = ring_0 r /\ (c1:B->A) (e u b1) = u)`
  (CONJUNCTS_THEN2 (LABEL_TAC "f2") (LABEL_TAC "f3")) THENL
   [CONJ_TAC THEN X_GEN_TAC `u:A` THEN DISCH_THEN(LABEL_TAC "uin") THENL
     [USE_THEN "cval" (MP_TAC o SPECL [`u:A`; `ring_0 r:A`]);
      USE_THEN "cval" (MP_TAC o SPECL [`ring_0 r:A`; `u:A`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC]) THEN
    MG_LSIMP_TAC ["s0"; "sm"; "b0in"; "b1in"; "uin"]
     [GROUP_MUL_RID; GROUP_MUL_LID; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pj th:B->B.
        (!x. pj x = (e:A->B->B) ((c0:B->A) x) b0) /\
        (!x. th x = group_mul G (e ((c1:B->A) x) b0) (e (c0 x) b1))`
  (X_CHOOSE_THEN `pj:B->B` (X_CHOOSE_THEN `th:B->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "td")))) THENL
   [MAP_EVERY EXISTS_TAC
     [`\x:B. (e:A->B->B) ((c0:B->A) x) b0`;
      `\x:B. group_mul G ((e:A->B->B) ((c1:B->A) x) b0)
                         (e ((c0:B->A) x) b1)`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* Normal forms on the multiples of b0 and b1. *)
  SUBGOAL_THEN
   `!u:A. u IN ring_carrier r
          ==> (pj:B->B) ((e:A->B->B) u b0) = e u b0 /\
              (th:B->B) (e u b0) = e u b1 /\
              th (e u b1) = e u b0 /\ pj (e u b1) = group_id G`
  (LABEL_TAC "nf") THENL
   [X_GEN_TAC `u:A` THEN DISCH_THEN(LABEL_TAC "uin") THEN
    MG_LSIMP_TAC
     ["pd"; "td"; "f2"; "f3"; "s0"; "sm"; "b0in"; "b1in"; "uin"]
     [GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  (* pj and th are endomorphisms. *)
  SUBGOAL_THEN `module_homomorphism r ((G,e:A->B->B),(G,e)) (pj:B->B)`
  (LABEL_TAC "pjh") THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    MG_LSIMP_TAC
     ["pd"; "cin"; "cadd"; "csm"; "sadd"; "smul"; "sm"; "b0in"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism r ((G,e:A->B->B),(G,e)) (th:B->B)`
  (LABEL_TAC "thh") THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [MG_LSIMP_TAC ["td"; "cin"; "sm"; "b0in"; "b1in"] [GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "yin")) THEN
      MG_LSIMP_TAC
       ["td"; "cadd"; "sadd"; "cin"; "xin"; "yin"; "b0in"; "b1in"] [] THEN
      SUBGOAL_THEN
       `(e:A->B->B) ((c1:B->A) x) b0 IN group_carrier G /\
        e ((c0:B->A) x) b1 IN group_carrier G /\
        e (c1 y) b0 IN group_carrier G /\ e (c0 y) b1 IN group_carrier G`
      (LABEL_TAC "mem") THENL
       [MG_LSIMP_TAC ["sm"; "cin"; "xin"; "yin"; "b0in"; "b1in"] [];
        ALL_TAC] THEN
      USE_THEN "ab" (fun th ->
        MG_LSIMP_TAC ["mem"]
         [GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] th; GROUP_MUL]);
      MG_LSIMP_TAC
       ["td"; "csm"; "smul"; "smm"; "cin"; "sm"; "b0in"; "b1in"] []];
    ALL_TAC] THEN
  MG_ENDO_CLAUSES_TAC "pjh" "p" THEN MG_ENDO_CLAUSES_TAC "thh" "t" THEN
  (* The identities. *)
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> pj (pj x) = pj x /\ th (th x) = x /\
              group_mul G (pj x) (th (pj (th x))) = x`
  (LABEL_TAC "idv") THENL
   [X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    USE_THEN "cin" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:B) IN group_carrier G`))) THEN
    USE_THEN "cexp" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2
      (MATCH_MP th (ASSUME `(x:B) IN group_carrier G`))))) THEN
    USE_THEN "pd" (MP_TAC o SPEC `x:B`) THEN
    USE_THEN "td" (MP_TAC o SPEC `x:B`) THEN
    ABBREV_TAC `s = (c0:B->A) x` THEN ABBREV_TAC `t = (c1:B->A) x` THEN
    DISCH_THEN(LABEL_TAC "tx") THEN DISCH_THEN(LABEL_TAC "px") THEN
    DISCH_THEN(LABEL_TAC "xe") THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sin") (LABEL_TAC "tin")) THEN
    MG_INST_THEN "nf" [`s:A`] ["sin"] (LABEL_TAC "ns") THEN
    MG_INST_THEN "nf" [`t:A`] ["tin"] (LABEL_TAC "nt") THEN
    MG_INST_THEN "pm" [`(e:A->B->B) t b0`; `(e:A->B->B) s b1`]
     ["sm"; "sin"; "tin"; "b0in"; "b1in"] (LABEL_TAC "pmi") THEN
    MG_INST_THEN "tm" [`(e:A->B->B) t b0`; `(e:A->B->B) s b1`]
     ["sm"; "sin"; "tin"; "b0in"; "b1in"] (LABEL_TAC "tmi") THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "px" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ns" (fun th -> REWRITE_TAC[th]);
      USE_THEN "tx" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      USE_THEN "tmi" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ns" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xe" (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      USE_THEN "ab" (MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      MG_LSIMP_TAC ["sm"; "sin"; "tin"; "b0in"; "b1in"] [];
      USE_THEN "px" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "tx" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pmi" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ns" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nt" (fun th -> REWRITE_TAC[th]) THEN
      MG_LSIMP_TAC ["sm"; "tin"; "b0in"] [GROUP_MUL_RID] THEN
      USE_THEN "nt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xe" (ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`pj:B->B`; `th:B->B`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pjh" ACCEPT_TAC; USE_THEN "thh" ACCEPT_TAC;
    USE_THEN "idv" ACCEPT_TAC; ALL_TAC] THEN
  (* The clause on a linear rho with the matrix (a,b;c,d). *)
  MAP_EVERY X_GEN_TAC [`rho:B->B`; `a:A`; `b:A`; `c:A`; `d:A`] THEN
  INTRO_TAC "rh an bn cn dn r0 r1" THEN
  MG_ENDO_CLAUSES_TAC "rh" "r" THEN
  X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
  MG_INST_THEN "cin" [`x:B`] ["xin"] (LABEL_TAC "sin" o CONJUNCT1) THEN
  USE_THEN "pd" (fun th -> REWRITE_TAC[SPEC `x:B` th]) THEN
  ABBREV_TAC `s = (c0:B->A) x` THEN
  MG_INST_THEN "nf" [`s:A`] ["sin"] (LABEL_TAC "ns") THEN
  USE_THEN "ns" (fun th -> REWRITE_TAC[th]) THEN
  MG_LSIMP_TAC
   ["rs"; "ts"; "smm"; "ns"; "r0"; "r1"; "sm"; "sin"; "an"; "bn"; "cn";
    "dn"; "b0in"; "b1in"; "ssym"] []);;


(* ------------------------------------------------------------------------- *)
(* 4. The base change of a framed module and the determinant on a common     *)
(* eigenplane.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The type of the elements of the base change (for this file only). *)

new_type_abbrev("mgf_x",`:(C#B->A)->bool`);;

(* An endomorphism of a module (G,e) given as a word in endomorphisms that   *)
(* are among the assumptions, with products in the group G (the module       *)
(* statement for the target is among the assumptions too).                   *)

let rec MG_ENDO_TAC : tactic = fun gl ->
  (REWRITE_TAC[ETA_AX] THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    MATCH_ACCEPT_TAC MODULE_HOMOMORPHISM_ID ORELSE
    (MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THEN MG_ENDO_TAC]) ORELSE
    (MATCH_MP_TAC MODULE_ENDOMORPHISM_COMPOSE THEN CONJ_TAC THEN
     MG_ENDO_TAC))) gl;;

(* For a goal !y. y IN c ==> l = r: the extensionality statement with the   *)
(* label "ext" at the two sides as functions of y.                           *)

let MG_EXT_TAC : tactic =
  W(fun (_,w) ->
    let y,bod = dest_forall w in
    let l,r = dest_eq(rand bod) in
    USE_THEN "ext" (fun ext ->
      MP_TAC(ISPECL [mk_abs(y,l); mk_abs(y,r)] ext)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC);;

let BASE_CHANGE_FRAMED_EIGENPLANE_DET = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (vg:B group) (vs:A->B->B)
    (hk:R ring) (act:R->B->B) b0 b1 rho a b c d q0
    (idx:K->bool) (op:K->B->B) (ev:K->C).
     field lf /\ ring_homomorphism (kf,lf) h /\
     module kf (vg,vs) /\ module hk (vg,act) /\
     (!m. m IN ring_carrier hk
          ==> module_homomorphism kf ((vg,vs),(vg,vs)) (act m)) /\
     (!s. s IN ring_carrier kf
          ==> ?m. m IN ring_carrier hk /\
                  !v. v IN group_carrier vg ==> act m v = vs s v) /\
     ~(b0 = b1) /\ module_basis hk (vg,act) {b0,b1} /\
     module_homomorphism kf ((vg,vs),(vg,vs)) rho /\
     module_homomorphism hk ((vg,act),(vg,act)) rho /\
     a IN ring_carrier hk /\ b IN ring_carrier hk /\
     c IN ring_carrier hk /\ d IN ring_carrier hk /\
     rho b0 = group_mul vg (act a b0) (act c b1) /\
     rho b1 = group_mul vg (act b b0) (act d b1) /\
     q0 IN ring_carrier kf /\
     (!v. v IN group_carrier vg
          ==> act a (act d v) =
              group_mul vg (act b (act c v)) (vs q0 v)) /\
     (!i. i IN idx
          ==> module_homomorphism kf ((vg,vs),(vg,vs)) (op i) /\
              ev i IN ring_carrier lf /\
              ?m. m IN ring_carrier hk /\
                  !v. v IN group_carrier vg ==> op i v = act m v) /\
     (?bs. bs HAS_SIZE 2 /\
           module_basis lf
            (subgroup_generated
              (FST(base_change_module (kf,lf) h (vg,vs)))
              {y | y IN group_carrier
                         (FST(base_change_module (kf,lf) h (vg,vs))) /\
                   !i. i IN idx
                       ==> base_change_map (kf,lf) h ((vg,vs),(vg,vs))
                            (op i) y =
                           SND(base_change_module (kf,lf) h (vg,vs))
                            (ev i) y},
             SND(base_change_module (kf,lf) h (vg,vs))) bs)
     ==> module_det lf
          (subgroup_generated
            (FST(base_change_module (kf,lf) h (vg,vs)))
            {y | y IN group_carrier
                       (FST(base_change_module (kf,lf) h (vg,vs))) /\
                 !i. i IN idx
                     ==> base_change_map (kf,lf) h ((vg,vs),(vg,vs))
                          (op i) y =
                         SND(base_change_module (kf,lf) h (vg,vs))
                          (ev i) y},
           SND(base_change_module (kf,lf) h (vg,vs)))
          (base_change_map (kf,lf) h ((vg,vs),(vg,vs)) rho) = h q0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fl hh mv mk alin sca b01 bas rl rhk an bn cn dn r0 r1 qin drel fam bsx"
  THEN
  USE_THEN "mk" (LABEL_TAC "asm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mk" (LABEL_TAC "assym" o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
  USE_THEN "mv" (LABEL_TAC "vsm" o MATCH_MP MODULE_SMUL) THEN
  (* The frame of (vg,act) over hk. *)
  MP_TAC(ISPECL [`hk:R ring`; `vg:B group`; `act:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pj:B->B` (X_CHOOSE_THEN `th:B->B`
    (DESTRUCT_TAC "pah tah idv frv"))) THEN
  REMOVE_THEN "frv" (MP_TAC o SPECL
   [`rho:B->B`; `a:R`; `b:R`; `c:R`; `d:R`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "frv")] THEN
  (* An endomorphism over hk is linear over kf. *)
  SUBGOAL_THEN
   `!u:B->B. module_homomorphism (hk:R ring) ((vg,act),(vg,act)) u
             ==> module_homomorphism (kf:A ring) ((vg,vs),(vg,vs)) u`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `u:B->B` THEN DISCH_THEN(LABEL_TAC "uh") THEN
    MG_ENDO_CLAUSES_TAC "uh" "u" THEN
    REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [USE_THEN "uh" (ACCEPT_TAC o CONJUNCT1 o
        REWRITE_RULE[module_homomorphism]);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sin") (LABEL_TAC "xin")) THEN
    USE_THEN "sca" (fun th -> X_CHOOSE_THEN `m:R`
      (CONJUNCTS_THEN2 (LABEL_TAC "min") (LABEL_TAC "meq"))
      (MATCH_MP th (ASSUME `(s:A) IN ring_carrier kf`))) THEN
    MG_INST_THEN "ui" [`x:B`] ["xin"] (LABEL_TAC "uxin") THEN
    MG_INST_THEN "meq" [`x:B`] ["xin"]
     (fun th -> REWRITE_TAC[GSYM th]) THEN
    MG_INST_THEN "meq" [`(u:B->B) x`] ["uxin"]
     (fun th -> REWRITE_TAC[GSYM th]) THEN
    MG_INST_THEN "us" [`m:R`; `x:B`] ["min"; "xin"] ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "lin" (fun lin ->
    USE_THEN "pah" (LABEL_TAC "pl" o MATCH_MP lin) THEN
    USE_THEN "tah" (LABEL_TAC "tl" o MATCH_MP lin)) THEN
  MG_ENDO_CLAUSES_TAC "pah" "p" THEN MG_ENDO_CLAUSES_TAC "tah" "t" THEN
  MG_ENDO_CLAUSES_TAC "rhk" "r" THEN
  (* The base change as a pair (xg,xs), the base change map bm, the unit *)
  (* map io and the eigenspace ee.                                       *)
  X_CHOOSE_THEN `xg:mgf_x group`
   (X_CHOOSE_THEN `xs:C->mgf_x->mgf_x` (LABEL_TAC "xeq"))
   (ISPEC `base_change_module (kf:A ring,lf:C ring) (h:A->C)
            (vg:B group,vs:A->B->B)` PAIR_SURJECTIVE) THEN
  REMOVE_THEN "xeq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "xeq" th) THEN
  ABBREV_TAC
   `bm = base_change_map (kf:A ring,lf:C ring) (h:A->C)
          ((vg:B group,vs:A->B->B),(vg,vs))` THEN
  ABBREV_TAC
   `io = module_tensor (kf:A ring)
          (algebra_module (kf,lf:C ring) (h:A->C),(vg:B group,vs:A->B->B))
          (ring_1 lf)` THEN
  W(fun (_,w) ->
    let st = rand(lhand(rand(rator(lhand w)))) in
    ABBREV_TAC(mk_eq(mk_var("ee",type_of st),st))) THEN
  SUBGOAL_THEN
   `!y:mgf_x. y IN ee <=>
              y IN group_carrier xg /\
              !i:K. i IN idx
                    ==> (bm:(B->B)->mgf_x->mgf_x) ((op:K->B->B) i) y =
                        (xs:C->mgf_x->mgf_x) (ev i) y`
  (LABEL_TAC "ein") THENL
   [EXPAND_TAC "ee" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `module lf (xg:mgf_x group,xs:C->mgf_x->mgf_x)`
  (LABEL_TAC "mx") THENL
   [MP_TAC(ISPECL
     [`kf:A ring`; `lf:C ring`; `h:A->C`; `(vg:B group,vs:A->B->B)`]
     MODULE_BASE_CHANGE_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `lf:C ring`; `h:A->C`; `(vg:B group,vs:A->B->B)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ioin") (LABEL_TAC "iom"))
   (LABEL_TAC "ios")) THEN
  USE_THEN "iom" (LABEL_TAC "iomr" o GSYM) THEN
  USE_THEN "ios" (LABEL_TAC "iosr" o GSYM) THEN
  SUBGOAL_THEN
   `!u:B->B. module_homomorphism (kf:A ring) ((vg,vs),(vg,vs)) u
             ==> module_homomorphism (lf:C ring) ((xg,xs),(xg,xs))
                  ((bm:(B->B)->mgf_x->mgf_x) u) /\
                 (!x. x IN group_carrier vg
                      ==> bm u ((io:B->mgf_x) x) = io (u x))`
  (LABEL_TAC "bmf") THENL
   [X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kf:A ring`; `lf:C ring`; `h:A->C`; `vg:B group`; `vs:A->B->B`;
      `vg:B group`; `vs:A->B->B`; `u:B->B`] BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXPAND_TAC "io" THEN USE_THEN "b2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k k':mgf_x->mgf_x.
        module_homomorphism (lf:C ring) ((xg,xs),(xg,xs)) k /\
        module_homomorphism lf ((xg,xs),(xg,xs)) k' /\
        (!x. x IN group_carrier vg ==> k ((io:B->mgf_x) x) = k' (io x))
        ==> !z. z IN group_carrier xg ==> k z = k' z`
  (LABEL_TAC "ext") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:A ring`; `lf:C ring`; `h:A->C`; `vg:B group`; `vs:A->B->B`;
      `xg:mgf_x group`; `xs:C->mgf_x->mgf_x`; `k:mgf_x->mgf_x`;
      `k':mgf_x->mgf_x`] BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  (* The base changes of pj, th, rho and of the elements of hk. *)
  USE_THEN "bmf" (fun bmf ->
    MAP_EVERY (fun (l,lh,li) -> USE_THEN l (fun th ->
        let cj = MATCH_MP bmf th in
        LABEL_TAC lh (CONJUNCT1 cj) THEN LABEL_TAC li (CONJUNCT2 cj)))
     ["pl","PH","PI"; "tl","TH","TI"; "rl","RH","RI"]) THEN
  SUBGOAL_THEN
   `!m:R. m IN ring_carrier hk
          ==> module_homomorphism (lf:C ring) ((xg,xs),(xg,xs))
               ((bm:(B->B)->mgf_x->mgf_x) (act m)) /\
              (!x. x IN group_carrier vg
                   ==> bm (act m) ((io:B->mgf_x) x) = io (act m x))`
  (LABEL_TAC "AF") THENL
   [X_GEN_TAC `m:R` THEN DISCH_TAC THEN
    USE_THEN "bmf" (fun th ->
      MATCH_MP_TAC(SPEC `(act:R->B->B) m` th)) THEN
    USE_THEN "alin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (tm,l,lh,li) ->
     MG_INST_THEN "AF" [tm] [l] (fun th ->
       LABEL_TAC lh (CONJUNCT1 th) THEN LABEL_TAC li (CONJUNCT2 th)))
   [`a:R`,"an","MAH","MAI"; `b:R`,"bn","MBH","MBI";
    `c:R`,"cn","MCH","MCI"; `d:R`,"dn","MDH","MDI"] THEN
  SUBGOAL_THEN `(h:A->C) q0 IN ring_carrier lf` (LABEL_TAC "hq") THENL
   [USE_THEN "hh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism lf ((xg,xs),(xg,xs))
     ((xs:C->mgf_x->mgf_x) ((h:A->C) q0))`
  (LABEL_TAC "SQ") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The identities of the frame on the base change. *)
  SUBGOAL_THEN
   `!y:mgf_x. y IN group_carrier xg
              ==> (bm:(B->B)->mgf_x->mgf_x) pj (bm pj y) = bm pj y`
  (LABEL_TAC "I1") THENL
   [MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC ["PI"; "pi"; "xin"; "idv"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:mgf_x. y IN group_carrier xg
              ==> (bm:(B->B)->mgf_x->mgf_x) th (bm th y) = y`
  (LABEL_TAC "I2") THENL
   [MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC ["TI"; "ti"; "xin"; "idv"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:mgf_x. y IN group_carrier xg
              ==> group_mul xg ((bm:(B->B)->mgf_x->mgf_x) pj y)
                               (bm th (bm pj (bm th y))) = y`
  (LABEL_TAC "I3") THENL
   [MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC ["PI"; "TI"; "pi"; "ti"; "xin"; "iomr"; "idv"] [];
    ALL_TAC] THEN
  (* The base changes of two commuting endomorphisms commute. *)
  SUBGOAL_THEN
   `!(u:B->B) (w:B->B).
        module_homomorphism (kf:A ring) ((vg,vs),(vg,vs)) u /\
        module_homomorphism kf ((vg,vs),(vg,vs)) w /\
        (!x. x IN group_carrier vg ==> w (u x) = u (w x))
        ==> !y:mgf_x. y IN group_carrier xg
              ==> (bm:(B->B)->mgf_x->mgf_x) w (bm u y) = bm u (bm w y)`
  (LABEL_TAC "cmt") THENL
   [MAP_EVERY X_GEN_TAC [`u:B->B`; `w:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ul") (CONJUNCTS_THEN2
     (LABEL_TAC "wl") (LABEL_TAC "ucm"))) THEN
    MG_ENDO_CLAUSES_TAC "ul" "u" THEN MG_ENDO_CLAUSES_TAC "wl" "w" THEN
    USE_THEN "bmf" (fun bmf ->
      MAP_EVERY (fun (l,lh,li) -> USE_THEN l (fun th ->
          let cj = MATCH_MP bmf th in
          LABEL_TAC lh (CONJUNCT1 cj) THEN LABEL_TAC li (CONJUNCT2 cj)))
       ["ul","UH","UI"; "wl","WH","WI"]) THEN
    MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC ["UI"; "WI"; "ui"; "wi"; "xin"; "ucm"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:R. m IN ring_carrier hk
          ==> !y:mgf_x. y IN group_carrier xg
                ==> (bm:(B->B)->mgf_x->mgf_x) (act m) (bm pj y) =
                    bm pj (bm (act m) y)`
  (LABEL_TAC "I4") THENL
   [X_GEN_TAC `m:R` THEN DISCH_THEN(LABEL_TAC "min") THEN
    USE_THEN "cmt" (fun th ->
      MATCH_MP_TAC(ISPECL [`pj:B->B`; `(act:R->B->B) m`] th)) THEN
    USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "alin" MATCH_MP_TAC THEN USE_THEN "min" ACCEPT_TAC;
      MG_LSIMP_TAC ["ps"; "min"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:mgf_x. y IN group_carrier xg
        ==> (bm:(B->B)->mgf_x->mgf_x) rho (bm pj y) =
            group_mul xg (bm (act (a:R)) (bm pj y))
                         (bm th (bm (act (c:R)) (bm pj y)))) /\
    (!y:mgf_x. y IN group_carrier xg
        ==> (bm:(B->B)->mgf_x->mgf_x) rho (bm th (bm pj y)) =
            group_mul xg (bm (act (b:R)) (bm pj y))
                         (bm th (bm (act (d:R)) (bm pj y))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "I5a") (LABEL_TAC "I5b")) THENL
   [CONJ_TAC THEN MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC; MG_ENDO_TAC; MG_ENDO_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC
     ["PI"; "TI"; "RI"; "MAI"; "MBI"; "MCI"; "MDI"; "pi"; "ti"; "asm";
      "an"; "bn"; "cn"; "dn"; "xin"; "iomr"; "frv"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:mgf_x. y IN group_carrier xg
        ==> (bm:(B->B)->mgf_x->mgf_x) (act (a:R)) (bm (act (d:R)) y) =
            group_mul xg (bm (act (b:R)) (bm (act (c:R)) y))
                         ((xs:C->mgf_x->mgf_x) ((h:A->C) q0) y)`
  (LABEL_TAC "I6") THENL
   [MG_EXT_TAC THEN REPEAT CONJ_TAC THENL
     [MG_ENDO_TAC; MG_ENDO_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_LSIMP_TAC
     ["MAI"; "MBI"; "MCI"; "MDI"; "asm"; "vsm"; "an"; "bn"; "cn"; "dn";
      "qin"; "xin"; "iomr"; "iosr"; "drel"] [];
    ALL_TAC] THEN
  (* The eigenspace ee is a submodule; the base change of an endomorphism *)
  (* that commutes with hk maps it into itself.                           *)
  SUBGOAL_THEN `submodule lf (xg:mgf_x group,xs:C->mgf_x->mgf_x) ee`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "ee" THEN
    MP_TAC(ISPECL
     [`lf:C ring`; `xg:mgf_x group`; `xs:C->mgf_x->mgf_x`; `idx:K->bool`;
      `\i:K. (bm:(B->B)->mgf_x->mgf_x) ((op:K->B->B) i)`; `ev:K->C`]
     SUBMODULE_COMMON_EIGENSPACE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "mx" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    USE_THEN "fam" (fun th ->
      let fi = MATCH_MP th (ASSUME `(i:K) IN idx`) in
      LABEL_TAC "opl" (CONJUNCT1 fi) THEN
      LABEL_TAC "evin" (CONJUNCT1(CONJUNCT2 fi))) THEN
    CONJ_TAC THENL
     [USE_THEN "bmf" (fun bmf -> USE_THEN "opl" (fun th ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP bmf th))));
      USE_THEN "evin" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "sub" (fun th ->
    LABEL_TAC "car" (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP SUBMODULE_IMP_SUBGROUP th))) THEN
  USE_THEN "mx" (fun m -> USE_THEN "sub" (fun s ->
    LABEL_TAC "mhs" (MATCH_MP MODULE_SUBMODULE (CONJ m s)))) THEN
  SUBGOAL_THEN `!y:mgf_x. y IN ee ==> y IN group_carrier xg`
  (LABEL_TAC "esub") THENL
   [USE_THEN "ein" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B->B.
        module_homomorphism (kf:A ring) ((vg,vs),(vg,vs)) u /\
        (!x. x IN group_carrier vg ==> u x IN group_carrier vg) /\
        (!n x. n IN ring_carrier (hk:R ring) /\ x IN group_carrier vg
               ==> u (act n x) = act n (u x))
        ==> module_homomorphism (lf:C ring)
              ((subgroup_generated xg ee,xs),(subgroup_generated xg ee,xs))
              ((bm:(B->B)->mgf_x->mgf_x) u)`
  (LABEL_TAC "stb") THENL
   [X_GEN_TAC `u:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ul") (CONJUNCTS_THEN2
     (LABEL_TAC "uin") (LABEL_TAC "ucm"))) THEN
    USE_THEN "bmf" (fun bmf -> USE_THEN "ul" (fun th ->
      LABEL_TAC "UH" (CONJUNCT1(MATCH_MP bmf th)))) THEN
    MG_ENDO_CLAUSES_TAC "UH" "U" THEN
    SUBGOAL_THEN
     `!y:mgf_x. y IN ee ==> (bm:(B->B)->mgf_x->mgf_x) u y IN ee`
    (LABEL_TAC "ust") THENL
     [X_GEN_TAC `y:mgf_x` THEN
      USE_THEN "ein" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "yeig")) THEN
      CONJ_TAC THENL
       [USE_THEN "Ui" MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
      USE_THEN "fam" (fun th ->
        let fi = MATCH_MP th (ASSUME `(i:K) IN idx`) in
        LABEL_TAC "opl" (CONJUNCT1 fi) THEN
        LABEL_TAC "evin" (CONJUNCT1(CONJUNCT2 fi)) THEN
        X_CHOOSE_THEN `m:R`
         (CONJUNCTS_THEN2 (LABEL_TAC "min") (LABEL_TAC "meq"))
         (CONJUNCT2(CONJUNCT2 fi))) THEN
      SUBGOAL_THEN
       `!x:B. x IN group_carrier vg
              ==> (op:K->B->B) i ((u:B->B) x) = u (op i x)`
      (LABEL_TAC "ocm") THENL
       [X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
        MG_INST_THEN "uin" [`x:B`] ["xin"] (LABEL_TAC "uxin") THEN
        MG_INST_THEN "meq" [`(u:B->B) x`] ["uxin"]
         (fun th -> REWRITE_TAC[th]) THEN
        MG_INST_THEN "meq" [`x:B`] ["xin"] (fun th -> REWRITE_TAC[th]) THEN
        MG_INST_THEN "ucm" [`m:R`; `x:B`] ["min"; "xin"]
         (ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      USE_THEN "cmt" (fun cmt -> USE_THEN "ul" (fun t1 ->
        USE_THEN "opl" (fun t2 -> USE_THEN "ocm" (fun t3 ->
          REWRITE_TAC[MATCH_MP
           (MP (ISPECL [`u:B->B`; `(op:K->B->B) i`] cmt)
               (CONJ t1 (CONJ t2 t3)))
           (ASSUME `(y:mgf_x) IN group_carrier xg`)])))) THEN
      USE_THEN "yeig" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:K) IN idx`)]) THEN
      MG_INST_THEN "Us" [`(ev:K->C) i`; `y:mgf_x`] ["evin"; "yin"]
       ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`lf:C ring`;
      `(subgroup_generated xg ee:mgf_x group,xs:C->mgf_x->mgf_x)`;
      `(xg:mgf_x group,xs:C->mgf_x->mgf_x)`; `ee:mgf_x->bool`;
      `(bm:(B->B)->mgf_x->mgf_x) u`]
     MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "car" (fun th ->
      REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "ust" ACCEPT_TAC] THEN
    MP_TAC(ISPECL
     [`lf:C ring`; `(xg:mgf_x group,xs:C->mgf_x->mgf_x)`;
      `(xg:mgf_x group,xs:C->mgf_x->mgf_x)`; `ee:mgf_x->bool`;
      `(bm:(B->B)->mgf_x->mgf_x) u`]
     MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "UH" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "stb" (fun stb ->
    MAP_EVERY (fun (tm,l1,l2,l3,l) ->
      USE_THEN l1 (fun t1 -> USE_THEN l2 (fun t2 -> USE_THEN l3 (fun t3 ->
        LABEL_TAC l (MP (SPEC tm stb) (CONJ t1 (CONJ t2 t3)))))))
     [`pj:B->B`,"pl","pi","ps","PS"; `th:B->B`,"tl","ti","ts","TS";
      `rho:B->B`,"rl","ri","rs","RS"]) THEN
  SUBGOAL_THEN
   `!m:R. m IN ring_carrier hk
          ==> module_homomorphism (lf:C ring)
               ((subgroup_generated xg ee,xs),(subgroup_generated xg ee,xs))
               ((bm:(B->B)->mgf_x->mgf_x) (act m))`
  (LABEL_TAC "AS") THENL
   [X_GEN_TAC `m:R` THEN DISCH_THEN(LABEL_TAC "min") THEN
    USE_THEN "stb" (fun th ->
      MATCH_MP_TAC(SPEC `(act:R->B->B) m` th)) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "alin" MATCH_MP_TAC THEN USE_THEN "min" ACCEPT_TAC;
      MG_LSIMP_TAC ["asm"; "min"] [];
      REPEAT STRIP_TAC THEN USE_THEN "assym" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (tm,l,ls) ->
     MG_INST_THEN "AS" [tm] [l] (LABEL_TAC ls))
   [`a:R`,"an","MAS"; `b:R`,"bn","MBS"; `c:R`,"cn","MCS";
    `d:R`,"dn","MDS"] THEN
  (* The determinant on the plane. *)
  REMOVE_THEN "bsx" (X_CHOOSE_THEN `bs:mgf_x->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bsz") (LABEL_TAC "bsb"))) THEN
  MP_TAC(ISPECL
   [`lf:C ring`; `subgroup_generated xg ee:mgf_x group`;
    `xs:C->mgf_x->mgf_x`; `bs:mgf_x->bool`;
    `(bm:(B->B)->mgf_x->mgf_x) pj`; `(bm:(B->B)->mgf_x->mgf_x) th`;
    `(bm:(B->B)->mgf_x->mgf_x) (act (a:R))`;
    `(bm:(B->B)->mgf_x->mgf_x) (act (b:R))`;
    `(bm:(B->B)->mgf_x->mgf_x) (act (c:R))`;
    `(bm:(B->B)->mgf_x->mgf_x) (act (d:R))`;
    `(bm:(B->B)->mgf_x->mgf_x) rho`; `(h:A->C) q0`]
   MODULE_DET_FRAMED_PLANE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "car" (fun th ->
    REWRITE_TAC[th; CONJUNCT2 SUBGROUP_GENERATED]) THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["fl"; "mhs"; "bsz"; "bsb"; "RS"; "PS"; "TS"; "MAS"; "MBS"; "MCS";
    "MDS"; "hq"] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `w:mgf_x` THEN DISCH_TAC THEN
  USE_THEN "esub" (fun th ->
    LABEL_TAC "wx" (MATCH_MP th (ASSUME `(w:mgf_x) IN ee`))) THEN
  MG_LSIMP_TAC
   ["I1"; "I2"; "I3"; "I4"; "I5a"; "I5b"; "I6"; "an"; "bn"; "cn"; "dn";
    "wx"] []);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviation of this file is removed; the interface and the      *)
(* type invention flag are restored.                                         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgf_x";;
the_interface := mg_framed_plane_saved_interface;;
type_invention_error := mg_framed_plane_saved_tie;;
