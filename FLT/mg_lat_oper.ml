(* ========================================================================= *)
(* Operators on a real torus and their integer matrices.                     *)
(*                                                                           *)
(* In the setting of REAL_TORUS_EQ (an additive map ee from the real         *)
(* functions on K into an abelian group tr, with kernel the functions that   *)
(* have integer values on a finite set ks) a map fo of tr "has the integer   *)
(* matrix N" if fo (ee r) = ee (r * N) for all r, where (r * N) y = sum_x    *)
(* r x * N x y. The matrix is determined by the map on ks (REAL_TORUS_       *)
(* INTEGER_MATRIX_UNIQUE); products of points, composites and integer powers *)
(* have the sum, the product and the scalar matrices (REAL_TORUS_MATRIX_ADD, *)
(* _MUL, _ZPOW). On the side of the periods: a complex matrix s with lam x * *)
(* s = sum_y n x y * lam y for rows lam x with real span is determined by    *)
(* the integer matrix n (PERIOD_MATRIX_UNIQUE). For maps ev t indexed by a   *)
(* polynomial ring over the integers (additive into products of points,      *)
(* multiplicative into composites, integer powers on the constants) whose    *)
(* variables have integer matrices and intertwining complex matrices, every  *)
(* ev t has such matrices (REAL_TORUS_POLY_MATRICES_CLOSED, _EXIST), and     *)
(* they can be chosen as a representation: Sm (t + t') = Sm t + Sm t',       *)
(* Sm (t t') = Sm t * Sm t', integer scalars on the constants, the given     *)
(* matrices on the variables (REAL_TORUS_POLY_REPRESENTATION).               *)
(* ========================================================================= *)

let mg_lat_oper_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_torus.ml";;
type_invention_error := true;;

let mg_lat_oper_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let SUM_DELTA_LMUL = prove
 (`!(s:K->bool) (c:K->real) x t.
        sum s (\k. (if k = x then t else &0) * c k) =
        if x IN s then t * c x else &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\k:K. (if k = x then t else &0) * (c:K->real) k) =
    (\k. if k = x then t * c x else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:K` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO];
    REWRITE_TAC[SUM_DELTA]]);;

(* Two points of the torus are equal exactly when the vectors differ by      *)
(* integers on ks.                                                           *)

let REAL_TORUS_EQ_IFF = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !r r'. ee r = ee r' <=> !k. k IN ks ==> integer (r k - r' k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    let neg = MATCH_MP REAL_TORUS_NEG ht in
    MAP_EVERY X_GEN_TAC [`r:K->real`; `r':K->real`] THEN
    MP_TAC(SPECL [`r:K->real`; `\k:K. --((r':K->real) k)`] e2) THEN
    REWRITE_TAC[neg; GSYM real_sub] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(ee:(K->real)->B) (\k. r k - r' k) = group_id tr` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM group_div] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_DIV_EQ_ID THEN REWRITE_TAC[e1];
      REWRITE_TAC[e3]]));;

(* The integer matrix of a map is determined on ks.                          *)

let REAL_TORUS_INTEGER_MATRIX_UNIQUE = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        FINITE ks /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !(N:K->K->int) (N':K->K->int).
              (!r. ee (\y. sum ks (\x. r x * real_of_int (N x y))) =
                   ee (\y. sum ks (\x. r x * real_of_int (N' x y))))
              ==> !x y. x IN ks /\ y IN ks ==> N x y = N' x y`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin,ht = CONJ_PAIR th in
    let eqiff = MATCH_MP REAL_TORUS_EQ_IFF ht in
    REPEAT GEN_TAC THEN REWRITE_TAC[eqiff] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\k:K. if k = x
             then inv(&2 * (real_of_int((N:K->K->int) x y) -
                            real_of_int((N':K->K->int) x y)))
             else &0`; `y:K`]) THEN
    ASM_REWRITE_TAC[SUM_DELTA_LMUL] THEN
    SUBGOAL_THEN
     `inv(&2 * (real_of_int((N:K->K->int) x y) -
                real_of_int((N':K->K->int) x y))) * real_of_int(N x y) -
      inv(&2 * (real_of_int(N x y) - real_of_int(N' x y))) *
      real_of_int(N' x y) = inv(&2)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~((N:K->K->int) x y = N' x y)` THEN
      REWRITE_TAC[int_eq] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_TAC THEN MP_TAC(SPECL [`1`; `2`] INTEGER_NUM_FRACTION) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN ARITH_TAC));;

(* The matrices of a product of points, of a composite and of integer        *)
(* powers.                                                                   *)

let REAL_TORUS_MATRIX_ADD = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        FINITE ks /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !(N:K->K->int) (N':K->K->int) r.
              group_mul tr
               (ee (\y. sum ks (\x. r x * real_of_int (N x y))))
               (ee (\y. sum ks (\x. r x * real_of_int (N' x y)))) =
              ee (\y. sum ks (\x. r x * real_of_int (N x y + N' x y)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin,ht = CONJ_PAIR th in
    let ab,e1,e2,e3 = mgx_parts ht in
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM e2] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:K` THEN
    REWRITE_TAC[int_add_th; REAL_ADD_LDISTRIB] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_ADD THEN ACCEPT_TAC fin));;

let REAL_TORUS_MATRIX_MUL = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        FINITE ks /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !(N:K->K->int) (N':K->K->int) r.
              ee (\z. sum ks
                       (\y. sum ks (\x. r x * real_of_int (N' x y)) *
                            real_of_int (N y z))) =
              ee (\z. sum ks
                       (\x. r x *
                            real_of_int (isum ks (\y. N' x y * N y z))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin,ht = CONJ_PAIR th in
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[fin] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL; int_isum; int_mul_th]));;

let REAL_TORUS_MATRIX_ZPOW = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        FINITE ks /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !a r. group_zpow tr (ee r) a =
                  ee (\y. sum ks
                           (\x. r x *
                                real_of_int (if x = y then a else &0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin,ht = CONJ_PAIR th in
    let zp = MATCH_MP REAL_TORUS_ZPOW ht
    and eq = MATCH_MP REAL_TORUS_EQ ht in
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM zp] THEN MATCH_MP_TAC eq THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `sum ks (\x:K. (if x = y then real_of_int a else &0) *
                    (r:K->real) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO; REAL_MUL_LZERO] THEN
      MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ASM_REWRITE_TAC[SUM_DELTA_LMUL]]));;

(* A complex matrix s with lam x * s = sum_y n x y * lam y, for rows lam x   *)
(* with real span, is determined by the integer matrix n.                    *)

let PERIOD_MATRIX_UNIQUE = prove
 (`!(Xs:P->bool) (js:J->bool) (n:P->P->int) (lam:P->J->complex)
    (s:J->J->complex) (s':J->J->complex).
        FINITE Xs /\ FINITE js /\
        (!u:J->complex.
            ?r:P->real.
                !j. j IN js ==> u j = vsum Xs (\y. Cx(r y) * lam y j)) /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s a j) =
                   vsum Xs (\y. Cx(real_of_int(n x y)) * lam y j)) /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s' a j) =
                   vsum Xs (\y. Cx(real_of_int(n x y)) * lam y j))
        ==> !a c. a IN js /\ c IN js ==> s a c = s' a c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (CONJUNCTS_THEN2 (LABEL_TAC "hs")
     (LABEL_TAC "hs'"))))) THEN
  MAP_EVERY X_GEN_TAC [`a0:J`; `c:J`] THEN STRIP_TAC THEN
  REMOVE_THEN "span" (MP_TAC o SPEC
   `\j:J. if j = a0 then Cx(&1) else Cx(&0)`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:P->real` (LABEL_TAC "r")) THEN
  SUBGOAL_THEN
   `!q:J->complex.
        q a0 =
        vsum Xs (\y:P. Cx(r y) *
                       vsum js (\a:J. (lam:P->J->complex) y a * q a))`
  (LABEL_TAC "col") THENL
   [X_GEN_TAC `q:J->complex` THEN
    TRANS_TAC EQ_TRANS
     `vsum js (\a:J. (if a = a0 then Cx(&1) else Cx(&0)) *
                     (q:J->complex) a)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_DELTA_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum js (\a:J. vsum Xs (\y:P. Cx(r y) * (lam:P->J->complex) y a) *
                     (q:J->complex) a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:J` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "r" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "col" (fun th ->
    GEN_REWRITE_TAC LAND_CONV
     [BETA_RULE(SPEC `\a:J. (s:J->J->complex) a c` th)] THEN
    GEN_REWRITE_TAC RAND_CONV
     [BETA_RULE(SPEC `\a:J. (s':J->J->complex) a c` th)]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs (\z:P. Cx(real_of_int((n:P->P->int) y z)) *
                   (lam:P->J->complex) z c)` THEN
  CONJ_TAC THENL
   [USE_THEN "hs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "hs'" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Maps ev t of the torus indexed by the elements t of a polynomial ring     *)
(* over the integers that are multiplicative, additive (into products of     *)
(* points) and integer powers on the constants: if the maps of the           *)
(* variables have integer matrices ng g, with complex matrices smg g that    *)
(* intertwine the rows lam x, then so has every ev t.                        *)
(* ------------------------------------------------------------------------- *)

let VSUM_DELTA_COMPLEX_LMUL = prove
 (`!(s:K->bool) a (c:complex) (f:K->complex).
        a IN s
        ==> vsum s (\k. (if k = a then c else Cx(&0)) * f k) = c * f a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum s (\k:K. (if k = a then c else Cx(&0)) * f k) =
    vsum s (\k. if k = a then c * (f:K->complex) a else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;


(* The four steps of the induction, with the matrices written out.           *)

let REAL_TORUS_POLY_MATRICES_CLOSED = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B) (js:J->bool)
    (lam:K->J->complex) (gens:V->bool) (ev:((V->num)->int)->B->B)
    (smg:V->J->J->complex) (ng:V->K->K->int).
        (FINITE ks /\ FINITE js /\
         (!a r. ev (poly_const integer_ring a) (ee r) =
                group_zpow tr (ee r) a) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_add (poly_ring integer_ring gens) t t') (ee r) =
                group_mul tr (ev t (ee r)) (ev t' (ee r))) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_mul (poly_ring integer_ring gens) t t') (ee r) =
                ev t (ev t' (ee r))) /\
         (!g r. g IN gens
                ==> ev (poly_var integer_ring g) (ee r) =
                    ee (\y. sum ks (\x. r x * real_of_int (ng g x y)))) /\
         (!g x j. g IN gens /\ x IN ks /\ j IN js
                  ==> vsum js (\a. lam x a * smg g a j) =
                      vsum ks (\y. Cx(real_of_int(ng g x y)) * lam y j))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> (!c.
            (!r. ev (poly_const integer_ring c)
                    (ee r) =
                 ee (\y. sum ks
                      (\x. r x *
                           real_of_int (if x = y then c else &0)))) /\
            (!x j. x IN ks /\ j IN js
                   ==> vsum js
                        (\a. lam x a *
                             (if a = j then Cx(real_of_int c) else Cx(&0))) =
                       vsum ks
                        (\y. Cx(real_of_int(if x = y then c else &0)) *
                             lam y j))) /\
            (!g. g IN gens
                 ==>
            (!r. ev (poly_var integer_ring g)
                    (ee r) =
                 ee (\y. sum ks
                      (\x. r x *
                           real_of_int (ng g x y)))) /\
            (!x j. x IN ks /\ j IN js
                   ==> vsum js
                        (\a. lam x a *
                             smg g a j) =
                       vsum ks
                        (\y. Cx(real_of_int(ng g x y)) *
                             lam y j))) /\
            (!t t' (s1:J->J->complex) (n1:K->K->int) (s2:J->J->complex)
              (n2:K->K->int).
                t IN ring_carrier (poly_ring integer_ring gens) /\
                t' IN ring_carrier (poly_ring integer_ring gens) /\
               ((!r. ev t
                        (ee r) =
                     ee (\y. sum ks
                          (\x. r x *
                               real_of_int (n1 x y)))) /\
                (!x j. x IN ks /\ j IN js
                       ==> vsum js
                            (\a. lam x a *
                                 s1 a j) =
                           vsum ks
                            (\y. Cx(real_of_int(n1 x y)) *
                                 lam y j))) /\
               ((!r. ev t'
                        (ee r) =
                     ee (\y. sum ks
                          (\x. r x *
                               real_of_int (n2 x y)))) /\
                (!x j. x IN ks /\ j IN js
                       ==> vsum js
                            (\a. lam x a *
                                 s2 a j) =
                           vsum ks
                            (\y. Cx(real_of_int(n2 x y)) *
                                 lam y j)))
                ==>
            (!r. ev (ring_add (poly_ring integer_ring gens) t t')
                    (ee r) =
                 ee (\y. sum ks
                      (\x. r x *
                           real_of_int (n1 x y + n2 x y)))) /\
            (!x j. x IN ks /\ j IN js
                   ==> vsum js
                        (\a. lam x a *
                             (s1 a j + s2 a j)) =
                       vsum ks
                        (\y. Cx(real_of_int(n1 x y + n2 x y)) *
                             lam y j))) /\
            (!t t' (s1:J->J->complex) (n1:K->K->int) (s2:J->J->complex)
              (n2:K->K->int).
                t IN ring_carrier (poly_ring integer_ring gens) /\
                t' IN ring_carrier (poly_ring integer_ring gens) /\
               ((!r. ev t
                        (ee r) =
                     ee (\y. sum ks
                          (\x. r x *
                               real_of_int (n1 x y)))) /\
                (!x j. x IN ks /\ j IN js
                       ==> vsum js
                            (\a. lam x a *
                                 s1 a j) =
                           vsum ks
                            (\y. Cx(real_of_int(n1 x y)) *
                                 lam y j))) /\
               ((!r. ev t'
                        (ee r) =
                     ee (\y. sum ks
                          (\x. r x *
                               real_of_int (n2 x y)))) /\
                (!x j. x IN ks /\ j IN js
                       ==> vsum js
                            (\a. lam x a *
                                 s2 a j) =
                           vsum ks
                            (\y. Cx(real_of_int(n2 x y)) *
                                 lam y j)))
                ==>
            (!r. ev (ring_mul (poly_ring integer_ring gens) t t')
                    (ee r) =
                 ee (\y. sum ks
                      (\x. r x *
                           real_of_int (isum ks (\z. n2 x z * n1 z y))))) /\
            (!x j. x IN ks /\ j IN js
                   ==> vsum js
                        (\a. lam x a *
                             vsum js (\b. s2 a b * s1 b j)) =
                       vsum ks
                        (\y. Cx(real_of_int(isum ks (\z. n2 x z * n1 z y))) *
                             lam y j)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let ha,ht = CONJ_PAIR th in
  let fin,evc,eva,evm,evg,hg =
    match CONJUNCTS ha with
      [a1;a2;a3;a4;a5;a6;a7] -> CONJ a1 ht,a3,a4,a5,a6,(a1,a2,a7)
    | _ -> failwith "REAL_TORUS_POLY_MATRICES_CLOSED" in
  let fks,fjs,hgen = hg in
  let madd = MATCH_MP REAL_TORUS_MATRIX_ADD fin
  and mmul = MATCH_MP REAL_TORUS_MATRIX_MUL fin
  and mzp = MATCH_MP REAL_TORUS_MATRIX_ZPOW fin in
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN REWRITE_TAC[evc; GSYM mzp] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `j:J`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `Cx(real_of_int c) * (lam:K->J->complex) x j` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum js (\a:J. (if a = j then Cx(real_of_int c) else Cx(&0)) *
                       (lam:K->J->complex) x a)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
        MATCH_MP_TAC VSUM_DELTA_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `vsum ks (\y:K. (if y = x then Cx(real_of_int c) else Cx(&0)) *
                       (lam:K->J->complex) y j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_CASES_TAC `y:K = x` THENL
         [FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[];
          ASM_REWRITE_TAC[int_of_num_th]];
        MATCH_MP_TAC VSUM_DELTA_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC evg THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC hgen THEN ASM_REWRITE_TAC[]];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(V->num)->int`; `t':(V->num)->int`; `s1:J->J->complex`;
    `n1:K->K->int`; `s2:J->J->complex`; `n2:K->K->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "h1"))
     (CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "h2"))))) THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`t:(V->num)->int`; `t':(V->num)->int`; `r:K->real`]
      eva) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_ACCEPT_TAC madd;
    MAP_EVERY X_GEN_TAC [`x:K`; `j:J`] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB; int_add_th; CX_ADD;
                COMPLEX_ADD_RDISTRIB] THEN
    SIMP_TAC[VSUM_ADD; fks; fjs] THEN BINOP_TAC THENL
     [USE_THEN "h1" MATCH_MP_TAC; USE_THEN "h2" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN
    MP_TAC(SPECL [`t:(V->num)->int`; `t':(V->num)->int`; `r:K->real`]
      evm) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_ACCEPT_TAC mmul;
    MAP_EVERY X_GEN_TAC [`x:K`; `j:J`] THEN STRIP_TAC THEN
    MATCH_MP_TAC PERIOD_MATRIX_PRODUCT_ROW THEN
    ASM_REWRITE_TAC[fks; fjs]]));;

(* Hence every ev t has such a pair of matrices.                             *)

let REAL_TORUS_POLY_MATRICES_EXIST = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B) (js:J->bool)
    (lam:K->J->complex) (gens:V->bool) (ev:((V->num)->int)->B->B)
    (smg:V->J->J->complex) (ng:V->K->K->int).
        (FINITE ks /\ FINITE js /\
         (!a r. ev (poly_const integer_ring a) (ee r) =
                group_zpow tr (ee r) a) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_add (poly_ring integer_ring gens) t t') (ee r) =
                group_mul tr (ev t (ee r)) (ev t' (ee r))) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_mul (poly_ring integer_ring gens) t t') (ee r) =
                ev t (ev t' (ee r))) /\
         (!g r. g IN gens
                ==> ev (poly_var integer_ring g) (ee r) =
                    ee (\y. sum ks (\x. r x * real_of_int (ng g x y)))) /\
         (!g x j. g IN gens /\ x IN ks /\ j IN js
                  ==> vsum js (\a. lam x a * smg g a j) =
                      vsum ks (\y. Cx(real_of_int(ng g x y)) * lam y j))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !t. t IN ring_carrier (poly_ring integer_ring gens)
                ==> ?(sm:J->J->complex) (N:K->K->int).
                      (!r. ev t (ee r) =
                           ee (\y. sum ks (\x. r x * real_of_int (N x y)))) /\
                      (!x j. x IN ks /\ j IN js
                             ==> vsum js (\a. lam x a * sm a j) =
                                 vsum ks
                                  (\y. Cx(real_of_int(N x y)) * lam y j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let cl = MATCH_MP REAL_TORUS_POLY_MATRICES_CLOSED th in
  let c1,ct1 = CONJ_PAIR cl in
  let c2,ct2 = CONJ_PAIR ct1 in
  let c3,c4 = CONJ_PAIR ct2 in
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`\(i:J) (j:J). if i = j then Cx(real_of_int c) else Cx(&0)`;
      `\(x:K) (y:K). if x = y then c:int else &0`] THEN
    REWRITE_TAC[] THEN ACCEPT_TAC(SPEC `c:int` c1);
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(smg:V->J->J->complex) i`; `(ng:V->K->K->int) i`] THEN
    FIRST_ASSUM(fun gin -> ACCEPT_TAC(MATCH_MP c2 gin));
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(V->num)->int`; `t':(V->num)->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:J->J->complex` (X_CHOOSE_THEN `n1:K->K->int`
       ASSUME_TAC))
     (X_CHOOSE_THEN `s2:J->J->complex` (X_CHOOSE_THEN `n2:K->K->int`
       ASSUME_TAC))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`\(i:J) (j:J). (s1:J->J->complex) i j + (s2:J->J->complex) i j`;
      `\(x:K) (y:K). (n1:K->K->int) x y + (n2:K->K->int) x y`] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC c3 THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC
     [`\(i:J) (j:J). vsum js (\k. (s2:J->J->complex) i k *
                                  (s1:J->J->complex) k j)`;
      `\(x:K) (z:K). isum ks (\y. (n2:K->K->int) x y * (n1:K->K->int) y z)`]
    THEN REWRITE_TAC[] THEN MATCH_MP_TAC c4 THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The representation: matrices Sm t, N t for all t at once, with Sm         *)
(* additive and multiplicative, integer scalars on the constants, and the    *)
(* given matrices on the variables (on the indices in js). The identities    *)
(* hold because N t is determined by ev t and Sm t by N t (the rows lam x    *)
(* have real span).                                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_TORUS_POLY_REPRESENTATION = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B) (js:J->bool)
    (lam:K->J->complex) (gens:V->bool) (ev:((V->num)->int)->B->B)
    (smg:V->J->J->complex) (ng:V->K->K->int).
        (FINITE ks /\ FINITE js /\
         (!a r. ev (poly_const integer_ring a) (ee r) =
                group_zpow tr (ee r) a) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_add (poly_ring integer_ring gens) t t') (ee r) =
                group_mul tr (ev t (ee r)) (ev t' (ee r))) /\
         (!t t' r.
            t IN ring_carrier (poly_ring integer_ring gens) /\
            t' IN ring_carrier (poly_ring integer_ring gens)
            ==> ev (ring_mul (poly_ring integer_ring gens) t t') (ee r) =
                ev t (ev t' (ee r))) /\
         (!g r. g IN gens
                ==> ev (poly_var integer_ring g) (ee r) =
                    ee (\y. sum ks (\x. r x * real_of_int (ng g x y)))) /\
         (!g x j. g IN gens /\ x IN ks /\ j IN js
                  ==> vsum js (\a. lam x a * smg g a j) =
                      vsum ks (\y. Cx(real_of_int(ng g x y)) * lam y j))) /\
        (!u:J->complex.
            ?r:K->real.
                !j. j IN js ==> u j = vsum ks (\y. Cx(r y) * lam y j)) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> ?(Sm:((V->num)->int)->J->J->complex)
             (N:((V->num)->int)->K->K->int).
              (!t r. t IN ring_carrier (poly_ring integer_ring gens)
                     ==> ev t (ee r) =
                         ee (\y. sum ks (\x. r x * real_of_int (N t x y)))) /\
              (!t x j. t IN ring_carrier (poly_ring integer_ring gens) /\
                       x IN ks /\ j IN js
                       ==> vsum js (\a. lam x a * Sm t a j) =
                           vsum ks
                            (\y. Cx(real_of_int(N t x y)) * lam y j)) /\
              (!c i j. i IN js /\ j IN js
                       ==> Sm (poly_const integer_ring c) i j =
                           if i = j then Cx(real_of_int c) else Cx(&0)) /\
              (!g. g IN gens
                   ==> !i j. i IN js /\ j IN js
                             ==> Sm (poly_var integer_ring g) i j =
                                 smg g i j) /\
              (!t t'. t IN ring_carrier (poly_ring integer_ring gens) /\
                      t' IN ring_carrier (poly_ring integer_ring gens)
                      ==> !i j. i IN js /\ j IN js
                                ==> Sm (ring_add (poly_ring integer_ring gens)
                                         t t') i j =
                                    Sm t i j + Sm t' i j) /\
              (!t t'. t IN ring_carrier (poly_ring integer_ring gens) /\
                      t' IN ring_carrier (poly_ring integer_ring gens)
                      ==> !i j. i IN js /\ j IN js
                                ==> Sm (ring_mul (poly_ring integer_ring gens)
                                         t t') i j =
                                    vsum js (\k. Sm t i k * Sm t' k j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let ha,rest = CONJ_PAIR th in
  let span,ht = CONJ_PAIR rest in
  let hc = CONJ ha ht in
  let ex = MATCH_MP REAL_TORUS_POLY_MATRICES_EXIST hc in
  let cl = MATCH_MP REAL_TORUS_POLY_MATRICES_CLOSED hc in
  let c1,ct1 = CONJ_PAIR cl in
  let c2,ct2 = CONJ_PAIR ct1 in
  let c3,c4 = CONJ_PAIR ct2 in
  let fks = el 0 (CONJUNCTS ha) and fjs = el 1 (CONJUNCTS ha) in
  let uniqn = MATCH_MP REAL_TORUS_INTEGER_MATRIX_UNIQUE (CONJ fks ht) in
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] ex) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `Sm:((V->num)->int)->J->J->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:((V->num)->int)->K->K->int` THEN
  DISCH_THEN(fun pt ->
  SUBGOAL_THEN
   `!t (s:J->J->complex) (n:K->K->int).
        t IN ring_carrier (poly_ring integer_ring gens) /\
        (!r. (ev:((V->num)->int)->B->B) t ((ee:(K->real)->B) r) =
             ee (\y. sum ks (\x. r x * real_of_int (n x y)))) /\
        (!x j. x IN ks /\ j IN js
               ==> vsum js (\a. (lam:K->J->complex) x a * s a j) =
                   vsum ks (\y. Cx(real_of_int(n x y)) * lam y j))
        ==> !i j. i IN js /\ j IN js
                  ==> (Sm:((V->num)->int)->J->J->complex) t i j = s i j`
  (LABEL_TAC "cmp") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th2 ->
      let tin,r1 = CONJ_PAIR th2 in
      let tor,hh = CONJ_PAIR r1 in
      let ptt = MATCH_MP pt tin in
      let neq = MATCH_MP uniqn
       (GEN `r:K->real`
         (TRANS (SYM(SPEC `r:K->real` (CONJUNCT1 ptt)))
                (SPEC `r:K->real` tor))) in
      MP_TAC(ISPECL
       [`ks:K->bool`; `js:J->bool`; `(N:((V->num)->int)->K->K->int) t`;
        `lam:K->J->complex`; `(Sm:((V->num)->int)->J->J->complex) t`;
        `s:J->J->complex`] PERIOD_MATRIX_UNIQUE) THEN
      REWRITE_TAC[fks; fjs; span; CONJUNCT2 ptt] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY X_GEN_TAC [`x:K`; `j:J`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`x:K`; `j:J`] hh) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC neq THEN
      ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun tin -> MATCH_ACCEPT_TAC(CONJUNCT1(MATCH_MP pt tin)));
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun tin -> MATCH_MP_TAC(CONJUNCT2(MATCH_MP pt tin))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:int` THEN
    USE_THEN "cmp" (MP_TAC o ISPECL
     [`poly_const integer_ring (c:int):(V->num)->int`;
      `\(i:J) (j:J). if i = j then Cx(real_of_int c) else Cx(&0)`;
      `\(x:K) (y:K). if x = y then c:int else &0`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[c1; POLY_CONST; INTEGER_RING; IN_UNIV];
    X_GEN_TAC `g:V` THEN DISCH_TAC THEN
    USE_THEN "cmp" (MP_TAC o ISPECL
     [`poly_var integer_ring (g:V)`; `(smg:V->J->J->complex) g`;
      `(ng:V->K->K->int) g`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(fun gin -> REWRITE_TAC[MATCH_MP c2 gin]) THEN
    ASM_REWRITE_TAC[POLY_VAR];
    MAP_EVERY X_GEN_TAC [`t:(V->num)->int`; `t':(V->num)->int`] THEN
    DISCH_THEN(fun th2 ->
      let tin,tin' = CONJ_PAIR th2 in
      let p1 = MATCH_MP pt tin and p2 = MATCH_MP pt tin' in
      USE_THEN "cmp" (MP_TAC o ISPECL
       [`ring_add (poly_ring integer_ring (gens:V->bool)) t t'`;
        `\(i:J) (j:J).
            (Sm:((V->num)->int)->J->J->complex) t i j + Sm t' i j`;
        `\(x:K) (y:K).
            (N:((V->num)->int)->K->K->int) t x y + N t' x y`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[tin; tin'];
        ACCEPT_TAC(BETA_RULE(MATCH_MP c3
         (CONJ tin (CONJ tin' (CONJ p1 p2)))))]);
    MAP_EVERY X_GEN_TAC [`t:(V->num)->int`; `t':(V->num)->int`] THEN
    DISCH_THEN(fun th2 ->
      let tin,tin' = CONJ_PAIR th2 in
      let p1 = MATCH_MP pt tin and p2 = MATCH_MP pt tin' in
      USE_THEN "cmp" (MP_TAC o ISPECL
       [`ring_mul (poly_ring integer_ring (gens:V->bool)) t t'`;
        `\(i:J) (j:J).
            vsum js (\k. (Sm:((V->num)->int)->J->J->complex) t i k *
                         Sm t' k j)`;
        `\(x:K) (z:K).
            isum ks (\y. (N:((V->num)->int)->K->K->int) t x y *
                         N t' y z)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[tin; tin'];
        SUBST1_TAC(MATCH_MP RING_MUL_SYM (CONJ tin tin')) THEN
        ACCEPT_TAC(BETA_RULE(MATCH_MP c4
         (CONJ tin' (CONJ tin (CONJ p2 p1)))))])])));;

the_interface := mg_lat_oper_saved_interface;;
type_invention_error := mg_lat_oper_saved_tie;;
