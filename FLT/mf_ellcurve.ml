(* ========================================================================= *)
(* The torus C/L and the Weierstrass curve: z |-> (wp t z, wpd t z) is a     *)
(* bijection from (C - L)/L onto the finite points of                        *)
(* y^2 = 4 x^3 - g_2 x - g_3, where L = lattice t.                           *)
(*                                                                           *)
(* Lattice coordinates. Every z is Cx(lcx t z) + Cx(lcy t z) * t with real   *)
(* lcx, lcy (LC_DECOMP), and both are real-linear (LC_LINEAR). The closed    *)
(* parallelogram with corner b is                                            *)
(*   pset b t = {z | 0 <= lcx t (z - b) <= 1 /\ 0 <= lcy t (z - b) <= 1},    *)
(* and pint b t is the same set with strict inequalities. It is convex and   *)
(* compact (CONVEX_PSET, COMPACT_PSET). The boundary path pgram b t runs     *)
(* b -> b + 1 -> b + 1 + t -> b + t -> b. It is a closed valid path whose    *)
(* image lies in pset b t DIFF pint b t (PGRAM_IMAGE_BOUNDARY), and it winds *)
(* once round every point of pint b t (PGRAM_WINDING). Opposite sides cancel *)
(* for a doubly periodic integrand, so such a function has integral 0 over   *)
(* pgram b t (PGRAM_PERIODIC_INTEGRAL).                                      *)
(*                                                                           *)
(* Zeros of wp - c. Near 0, z^2 (wp t z - c) -> 1 (WP_POLE_LIM), so the      *)
(* zeros stay away from the lattice (WP_NE_NEAR_LATTICE). A bounded set      *)
(* meets only finitely many lattice points (LATTICE_BOUNDED_FINITE). By the  *)
(* isolated zeros theorem, a compact set contains only finitely many zeros   *)
(* (WP_ZEROS_FINITE). At a zero z, wp t w - c = (w - z)^n g(w) with          *)
(* g(z) <> 0 (WP_ZERO_FACTOR). Hence wpd/(wp - c) - n/(w - z) has a limit at *)
(* z, and n >= 2 if wpd t z = 0 (WP_LOGDERIV_ZERO). Also wpd/(wp - c) + 2/w  *)
(* has a limit at 0 (WP_LOGDERIV_POLE).                                      *)
(*                                                                           *)
(* The count. Cauchy's theorem on a convex open set holds for a function     *)
(* with finitely many removable points, that is points where it has a limit  *)
(* (CAUCHY_REMOVABLE_CONVEX). We choose the corner b so that 0 lies in pint  *)
(* b t, no other lattice point is in pint b t, and the boundary misses a     *)
(* given finite set (PGRAM_BASE_CHOICE). We also choose an open convex       *)
(* neighbourhood of pset b t that contains no further zeros or lattice       *)
(* points (PSET_NEIGHBOURHOOD). Integrating wpd/(wp - c) over pgram b t      *)
(* gives 0 by periodicity (PGRAM_LOGDERIV_INTEGRAL). Subtracting the         *)
(* principal parts gives the argument principle (WP_ARGUMENT_PRINCIPLE): the *)
(* orders of the zeros in pint b t sum to 2, the order of the pole at 0.     *)
(* Thus every value is taken exactly twice mod L, counting multiplicity      *)
(* (WP_ZERO_COUNT).                                                          *)
(*                                                                           *)
(* Consequences. No three zeros of wp - wp(z1) are pairwise incongruent mod  *)
(* L (WP_THREE_ZEROS). If wpd vanishes at a zero of wp - c, there is no      *)
(* other zero mod L (WP_DOUBLE_ZERO). Hence the zeros of wpd are             *)
(* half-periods (WPD_ZERO_HALF_PERIOD), and wp t a = wp t b implies a == b   *)
(* or a == -b mod L (WP_TWO_TO_ONE). So (wp, wpd) separates classes mod L    *)
(* (WEIERSTRASS_INJECTIVE, WEIERSTRASS_MAP_EQ). With WEIERSTRASS_ODE and     *)
(* WEIERSTRASS_CURVE_POINT this gives WEIERSTRASS_BIJECTION.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 58 of the 64 theorems of this file are kept.  *)

needs "FLT/mf_weierstrass.ml";;
let mf_ellcurve_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Lattice coordinates: z = Cx(lcx t z) + Cx(lcy t z) * t.                   *)
(* ------------------------------------------------------------------------- *)

let lcx = new_definition
 `lcx t z = Re z - Im z / Im t * Re t`;;

let lcy = new_definition
 `lcy t z = Im z / Im t`;;

let LC_DECOMP = prove
 (`!t z. t IN upper_halfplane ==> z = Cx(lcx t z) + Cx(lcy t z) * t`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; lcx; lcy] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
              IM_CX] THEN
  UNDISCH_TAC `&0 < Im t` THEN CONV_TAC REAL_FIELD);;

let LC_COMB = prove
 (`!t x y. t IN upper_halfplane
           ==> lcx t (Cx x + Cx y * t) = x /\ lcy t (Cx x + Cx y * t) = y`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; lcx; lcy; RE_ADD; IM_ADD; RE_MUL_CX;
              IM_MUL_CX; RE_CX;
              IM_CX] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < Im t` THEN CONV_TAC REAL_FIELD);;

let LC_LINEAR = prove
 (`!t z w u.
        lcx t (z + w) = lcx t z + lcx t w /\
        lcy t (z + w) = lcy t z + lcy t w /\
        lcx t (z - w) = lcx t z - lcx t w /\
        lcy t (z - w) = lcy t z - lcy t w /\
        lcx t (Cx u * z) = u * lcx t z /\ lcy t (Cx u * z) = u * lcy t z`,
  REWRITE_TAC[lcx; lcy; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX;
              IM_MUL_CX] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let LC_ONE = prove
 (`!t. lcx t (Cx(&1)) = &1 /\ lcy t (Cx(&1)) = &0`,
  REWRITE_TAC[lcx; lcy; RE_CX; IM_CX; real_div; REAL_MUL_LZERO] THEN
  REAL_ARITH_TAC);;

let LC_T = prove
 (`!t. t IN upper_halfplane ==> lcx t t = &0 /\ lcy t t = &1`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; lcx; lcy] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `&0 < Im t` THEN CONV_TAC REAL_FIELD);;

let LC_LAT = prove
 (`!t m n. t IN upper_halfplane
           ==> lcx t (mf_lat t (m,n)) = real_of_int n /\
               lcy t (mf_lat t (m,n)) = real_of_int m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[mf_lat; FST; SND] THEN
  ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN ASM_SIMP_TAC[LC_COMB]);;

let LC_DOT = prove
 (`!t z. lcx t z = vector[&1; --(Re t / Im t)] dot z /\
         lcy t z = vector[&0; inv(Im t)] dot z`,
  REWRITE_TAC[lcx; lcy; DOT_2; VECTOR_2; RE_DEF; IM_DEF] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The closed parallelogram, its interior part, and the boundary path.       *)
(* ------------------------------------------------------------------------- *)

let pset = new_definition
 `pset b t = {z | &0 <= lcx t (z - b) /\ lcx t (z - b) <= &1 /\
                  &0 <= lcy t (z - b) /\ lcy t (z - b) <= &1}`;;

let pint = new_definition
 `pint b t = {z | &0 < lcx t (z - b) /\ lcx t (z - b) < &1 /\
                  &0 < lcy t (z - b) /\ lcy t (z - b) < &1}`;;

let pgram = new_definition
 `pgram b t = linepath(b,b + Cx(&1)) ++ linepath(b + Cx(&1),b + Cx(&1) + t) ++
              linepath(b + Cx(&1) + t,b + t) ++ linepath(b + t,b)`;;

let PINT_SUBSET_PSET = prove
 (`!b t. pint b t SUBSET pset b t`,
  REWRITE_TAC[pint; pset; SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let CONVEX_COMB_LE = prove
 (`!u v x y a c.
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        a <= x /\ x <= c /\ a <= y /\ y <= c
        ==> a <= u * x + v * y /\ u * x + v * y <= c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= u * (x - a) /\ &0 <= v * (y - a) /\
                &0 <= u * (c - x) /\ &0 <= v * (c - y)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `u * a + v * a = a:real /\ u * c + v * c = c:real` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN ASM_REWRITE_TAC[REAL_MUL_LID];
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN REAL_ARITH_TAC]);;

let CONVEX_COMB_LT = prove
 (`!u v x y a c.
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        a < x /\ x < c /\ a < y /\ y < c
        ==> a < u * x + v * y /\ u * x + v * y < c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u * a + v * a = a:real /\ u * c + v * c = c:real` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN ASM_REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  ASM_CASES_TAC `u = &0` THENL
   [SUBGOAL_THEN `v = &1` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < u * (x - a) /\ &0 <= v * (y - a) /\
                &0 < u * (c - x) /\ &0 <= v * (c - y)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN REAL_ARITH_TAC]);;

let CONVEX_LC_SET = prove
 (`!b t x y u v.
        u + v = &1
        ==> lcx t ((u % x + v % y) - b) =
            u * lcx t (x - b) + v * lcx t (y - b) /\
            lcy t ((u % x + v % y) - b) =
            u * lcy t (x - b) + v * lcy t (y - b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u % x + v % y) - b = Cx u * (x - b) + Cx v * (y - b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_CMUL] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[LC_LINEAR]]);;

let CONVEX_PSET = prove
 (`!b t. convex(pset b t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[convex; pset; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`; `u:real`; `v:real`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CONVEX_LC_SET] THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `lcx t (x - b)`; `lcx t (y - b)`;
                `&0`; `&1`] CONVEX_COMB_LE) THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `lcy t (x - b)`; `lcy t (y - b)`;
                `&0`; `&1`] CONVEX_COMB_LE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CONVEX_PINT = prove
 (`!b t. convex(pint b t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[convex; pint; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`; `u:real`; `v:real`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CONVEX_LC_SET] THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `lcx t (x - b)`; `lcx t (y - b)`;
                `&0`; `&1`] CONVEX_COMB_LT) THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `lcy t (x - b)`; `lcy t (y - b)`;
                `&0`; `&1`] CONVEX_COMB_LT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CLOSED_PSET = prove
 (`!b t. closed(pset b t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `pset b t =
    {z | --(vector[&1; --(Re t / Im t)]) dot z <= --(lcx t b)} INTER
    {z | vector[&1; --(Re t / Im t)] dot z <= &1 + lcx t b} INTER
    {z | --(vector[&0; inv(Im t)]) dot z <= --(lcy t b)} INTER
    {z | vector[&0; inv(Im t)] dot z <= &1 + lcy t b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; pset; IN_ELIM_THM; IN_INTER; LC_LINEAR] THEN
    REWRITE_TAC[DOT_LNEG; GSYM LC_DOT] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[CLOSED_HALFSPACE_LE]]);;

let VALID_PATH_PGRAM = prove
 (`!b t. valid_path(pgram b t)`,
  REWRITE_TAC[pgram] THEN
  SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
           PATHFINISH_JOIN; PATHSTART_LINEPATH; PATHFINISH_LINEPATH]);;

let PGRAM_CLOSED = prove
 (`!b t. pathfinish(pgram b t) = pathstart(pgram b t)`,
  REWRITE_TAC[pgram; PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
              PATHFINISH_LINEPATH]);;

let PATH_IMAGE_PGRAM = prove
 (`!b t. path_image(pgram b t) =
         segment[b,b + Cx(&1)] UNION segment[b + Cx(&1),b + Cx(&1) + t] UNION
         segment[b + Cx(&1) + t,b + t] UNION segment[b + t,b]`,
  REWRITE_TAC[pgram] THEN
  SIMP_TAC[PATH_IMAGE_JOIN; PATHSTART_JOIN; PATHFINISH_JOIN;
           PATHSTART_LINEPATH; PATHFINISH_LINEPATH; PATH_IMAGE_LINEPATH]);;

let PGRAM_BOUNDARY_POINT = prove
 (`!b t z x y.
        t IN upper_halfplane /\ z = b + Cx x + Cx y * t /\
        &0 <= x /\ x <= &1 /\ &0 <= y /\ y <= &1 /\
        (x = &0 \/ x = &1 \/ y = &0 \/ y = &1)
        ==> z IN pset b t DIFF pint b t`,
  REWRITE_TAC[pset; pint; IN_DIFF; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(b + x + y) - b:complex = x + y`] THEN
  ASM_SIMP_TAC[LC_COMB] THEN ASM_REAL_ARITH_TAC);;

let PGRAM_IMAGE_BOUNDARY = prove
 (`!b t. t IN upper_halfplane
  ==> path_image(pgram b t) SUBSET pset b t DIFF pint b t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[PATH_IMAGE_PGRAM; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; IN_SEGMENT] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC PGRAM_BOUNDARY_POINT THEN ASM_REWRITE_TAC[] THENL
   [MAP_EVERY EXISTS_TAC [`u:real`; `&0`];
    MAP_EVERY EXISTS_TAC [`&1`; `u:real`];
    MAP_EVERY EXISTS_TAC [`&1 - u`; `&1`];
    MAP_EVERY EXISTS_TAC [`&0`; `&1 - u`]] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_SUB] THEN
  (CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC]));;

let PATH_INTEGRAL_LINEPATH_TRANSLATE = prove
 (`!f a b w. path_integral (linepath(w + a,w + b)) f =
             path_integral (linepath(a,b)) (\z. f(w + z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[path_integral; HAS_PATH_INTEGRAL_LINEPATH] THEN
  REWRITE_TAC[LINEPATH_TRANSLATION; o_THM;
              COMPLEX_RING `(w + b) - (w + a):complex = b - a`]);;

let PATH_INTEGRAL_LINEPATH_REVERSE = prove
 (`!f a b. f continuous_on segment[a,b]
           ==> path_integral (linepath(b,a)) f =
               --path_integral (linepath(a,b)) f`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [GSYM REVERSEPATH_LINEPATH] THEN
  MATCH_MP_TAC PATH_INTEGRAL_REVERSEPATH THEN
  ASM_SIMP_TAC[VALID_PATH_LINEPATH; PATH_INTEGRABLE_CONTINUOUS_LINEPATH]);;

let PGRAM_SEGMENTS_CONTINUOUS = prove
 (`!(g:complex->real^N) b t. g continuous_on path_image(pgram b t)
           ==> g continuous_on segment[b,b + Cx(&1)] /\
               g continuous_on segment[b + Cx(&1),b + Cx(&1) + t] /\
               g continuous_on segment[b + Cx(&1) + t,b + t] /\
               g continuous_on segment[b + t,b]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PATH_IMAGE_PGRAM] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
  SET_TAC[]);;

let HAS_PATH_INTEGRAL_PGRAM = prove
 (`!g b t. g continuous_on path_image(pgram b t)
           ==> (g has_path_integral
                (path_integral (linepath(b,b + Cx(&1))) g +
                 path_integral (linepath(b + Cx(&1),b + Cx(&1) + t)) g +
                 path_integral (linepath(b + Cx(&1) + t,b + t)) g +
                 path_integral (linepath(b + t,b)) g)) (pgram b t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PGRAM_SEGMENTS_CONTINUOUS) THEN
  REWRITE_TAC[pgram] THEN
  REPEAT(MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN THEN
         SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
                  PATHFINISH_JOIN; PATHSTART_LINEPATH;
                    PATHFINISH_LINEPATH] THEN
         CONJ_TAC) THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN ASM_REWRITE_TAC[]);;

let PGRAM_PERIODIC_INTEGRAL = prove
 (`!g b t.
        g continuous_on path_image(pgram b t) /\
        (!z. z IN segment[b,b + t] ==> g(Cx(&1) + z) = g z) /\
        (!z. z IN segment[b,b + Cx(&1)] ==> g(t + z) = g z)
        ==> (g has_path_integral Cx(&0)) (pgram b t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_PGRAM) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PGRAM_SEGMENTS_CONTINUOUS) THEN
  SUBGOAL_THEN
   `path_integral (linepath(b + Cx(&1),b + Cx(&1) + t)) g =
    path_integral (linepath(b,b + t)) g /\
    path_integral (linepath(b + t,b + Cx(&1) + t)) g =
    path_integral (linepath(b,b + Cx(&1))) g`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `linepath(b + Cx(&1),b + Cx(&1) + t) =
                    linepath(Cx(&1) + b,Cx(&1) + (b + t))`
      SUBST1_TAC THENL
       [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC];
      SUBGOAL_THEN `linepath(b + t,b + Cx(&1) + t) =
                    linepath(t + b,t + (b + Cx(&1)))`
      SUBST1_TAC THENL
       [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC]] THEN
    REWRITE_TAC[PATH_INTEGRAL_LINEPATH_TRANSLATE] THEN
    MATCH_MP_TAC PATH_INTEGRAL_EQ THEN
    ASM_SIMP_TAC[PATH_IMAGE_LINEPATH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path_integral (linepath(b + Cx(&1) + t,b + t)) g =
    --path_integral (linepath(b + t,b + Cx(&1) + t)) g /\
    path_integral (linepath(b + t,b)) g =
    --path_integral (linepath(b,b + t)) g`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PATH_INTEGRAL_LINEPATH_REVERSE THEN
    ONCE_REWRITE_TAC[SEGMENT_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The winding number of the parallelogram about interior points is 1.      *)
(* ------------------------------------------------------------------------- *)

let HAS_PATH_INTEGRAL_JOIN3 = prove
 (`!g a b c d.
        g continuous_on segment[a,b] /\ g continuous_on segment[b,c] /\
        g continuous_on segment[c,d]
        ==> (g has_path_integral
             (path_integral (linepath(a,b)) g +
              path_integral (linepath(b,c)) g +
              path_integral (linepath(c,d)) g))
            (linepath(a,b) ++ linepath(b,c) ++ linepath(c,d))`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN THEN
         SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
                  PATHFINISH_JOIN; PATHSTART_LINEPATH;
                    PATHFINISH_LINEPATH] THEN
         CONJ_TAC) THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN
  MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN ASM_REWRITE_TAC[]);;

let LC_SEGMENT = prove
 (`!b t z a c.
        t IN upper_halfplane /\ z IN segment[a,c]
        ==> ?u. &0 <= u /\ u <= &1 /\
                lcx t (z - b) = (&1 - u) * lcx t (a - b) + u * lcx t (c - b) /\
                lcy t (z - b) = (&1 - u) * lcy t (a - b) + u * lcy t (c - b)`,
  REWRITE_TAC[IN_SEGMENT] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `u:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONVEX_LC_SET THEN REAL_ARITH_TAC);;

let COLLINEAR_PGRAM_TRIANGLE = prove
 (`!b t. t IN upper_halfplane ==> ~collinear{b,b + Cx(&1),b + Cx(&1) + t}`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; COLLINEAR_3_2D] THEN
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_ADD; IM_ADD; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let PGRAM_WINDING = prove
 (`!b t p. t IN upper_halfplane /\ p IN pint b t
  ==> winding_number(pgram b t,p) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `pint b t INTER path_image(pgram b t) = {}` ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:complex`; `t:complex`] PGRAM_IMAGE_BOUNDARY) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pint b t`; `pgram b t`] WINDING_NUMBER_CONSTANT) THEN
  ASM_SIMP_TAC[VALID_PATH_IMP_PATH; VALID_PATH_PGRAM; PGRAM_CLOSED;
               CONVEX_CONNECTED; CONVEX_PINT] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:complex`) THEN
  ABBREV_TAC `p0 = b + Cx(&3 / &4) + Cx(&1 / &4) * t` THEN
  SUBGOAL_THEN `lcx t (p0 - b) = &3 / &4 /\ lcy t (p0 - b) = &1 / &4`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN
    ASM_SIMP_TAC[COMPLEX_RING `(b + x + y) - b:complex = x + y`; LC_COMB];
    ALL_TAC] THEN
  SUBGOAL_THEN `p0 IN pint b t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[pint; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `winding_number(pgram b t,p0) = Cx(&1)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  SUBGOAL_THEN `~(p0 IN path_image(pgram b t))` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p0 IN segment[b,b + Cx(&1) + t])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`b:complex`; `t:complex`; `p0:complex`; `b:complex`;
                  `b + Cx(&1) + t`] LC_SEGMENT) THEN
    ASM_SIMP_TAC[COMPLEX_SUB_REFL;
                 COMPLEX_RING `(b + x + y) - b:complex = x + y`;
                 LC_LINEAR; LC_ONE; LC_T] THEN
    REWRITE_TAC[lcx; lcy; RE_CX; IM_CX; real_div; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ff = \w. Cx(&1) / (w - p0)` THEN
  SUBGOAL_THEN `!s. ~(p0 IN s) ==> (ff:complex->complex) continuous_on s`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ff" THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `jj = \a c. path_integral (linepath(a,c)) ff` THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * winding_number(pgram b t,p0) =
    jj b (b + Cx(&1)) + jj (b + Cx(&1)) (b + Cx(&1) + t) +
    jj (b + Cx(&1) + t) (b + t) + jj (b + t) b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`ff:complex->complex`; `pgram b t`] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_WINDING_NUMBER THEN
      ASM_REWRITE_TAC[VALID_PATH_PGRAM];
      EXPAND_TAC "jj" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_PGRAM THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii *
    winding_number(linepath(b,b + Cx(&1)) ++
                   linepath(b + Cx(&1),b + Cx(&1) + t) ++
                   linepath(b + Cx(&1) + t,b),p0) =
    jj b (b + Cx(&1)) + jj (b + Cx(&1)) (b + Cx(&1) + t) +
    jj (b + Cx(&1) + t) b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`ff:complex->complex`;
      `linepath(b,b + Cx(&1)) ++ linepath(b + Cx(&1),b + Cx(&1) + t) ++
       linepath(b + Cx(&1) + t,b)`] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_WINDING_NUMBER THEN
      SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
               PATHFINISH_JOIN; PATHSTART_LINEPATH; PATHFINISH_LINEPATH;
               PATH_IMAGE_JOIN; PATH_IMAGE_LINEPATH; IN_UNION] THEN
      UNDISCH_TAC `~(p0 IN path_image(pgram b t))` THEN
      UNDISCH_TAC `~(p0 IN segment[b,b + Cx(&1) + t])` THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN
      REWRITE_TAC[ISPECL [`b + Cx(&1) + t`; `b:complex`]
        (CONJUNCT1 SEGMENT_SYM)] THEN MESON_TAC[];
      EXPAND_TAC "jj" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN3 THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `~(p0 IN path_image(pgram b t))` THEN
      UNDISCH_TAC `~(p0 IN segment[b,b + Cx(&1) + t])` THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN
      REWRITE_TAC[ISPECL [`b + Cx(&1) + t`; `b:complex`]
        (CONJUNCT1 SEGMENT_SYM)] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii *
    winding_number(linepath(b,b + Cx(&1) + t) ++
                   linepath(b + Cx(&1) + t,b + t) ++
                   linepath(b + t,b),p0) =
    jj b (b + Cx(&1) + t) + jj (b + Cx(&1) + t) (b + t) + jj (b + t) b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`ff:complex->complex`;
      `linepath(b,b + Cx(&1) + t) ++ linepath(b + Cx(&1) + t,b + t) ++
       linepath(b + t,b)`] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_WINDING_NUMBER THEN
      SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
               PATHFINISH_JOIN; PATHSTART_LINEPATH; PATHFINISH_LINEPATH;
               PATH_IMAGE_JOIN; PATH_IMAGE_LINEPATH; IN_UNION] THEN
      UNDISCH_TAC `~(p0 IN path_image(pgram b t))` THEN
      UNDISCH_TAC `~(p0 IN segment[b,b + Cx(&1) + t])` THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN MESON_TAC[];
      EXPAND_TAC "jj" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN3 THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `~(p0 IN path_image(pgram b t))` THEN
      UNDISCH_TAC `~(p0 IN segment[b,b + Cx(&1) + t])` THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `jj (b + Cx(&1) + t) b = --(jj b (b + Cx(&1) + t)):complex`
  ASSUME_TAC THENL
   [EXPAND_TAC "jj" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC PATH_INTEGRAL_LINEPATH_REVERSE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `winding_number(linepath(b,b + Cx(&1)) ++
                   linepath(b + Cx(&1),b + Cx(&1) + t) ++
                   linepath(b + Cx(&1) + t,b),p0) = Cx(&1)`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) WINDING_NUMBER_TRIANGLE o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INTERIOR_CONVEX_HULL_3; COLLINEAR_PGRAM_TRIANGLE] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&1 / &4`; `&1 / &2`; `&1 / &4`] THEN
      EXPAND_TAC "p0" THEN REWRITE_TAC[COMPLEX_CMUL; CX_DIV] THEN
      REWRITE_TAC[CONJ_ASSOC] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `((b + Cx(&1)) - b) * cnj((b + Cx(&1)) - p0) =
                  Cx(&1 / &4) - Cx(&1 / &4) * cnj t`
    SUBST1_TAC THENL
     [EXPAND_TAC "p0" THEN REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_CX] THEN
      REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[IM_SUB; IM_MUL_CX; IM_CX; IM_CNJ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `winding_number(linepath(b,b + Cx(&1) + t) ++
                   linepath(b + Cx(&1) + t,b + t) ++
                   linepath(b + t,b),p0) = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WINDING_NUMBER_ZERO_OUTSIDE THEN
    EXISTS_TAC `convex hull {b,b + Cx(&1) + t,b + t}` THEN
    SIMP_TAC[VALID_PATH_IMP_PATH; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
             PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
             PATHFINISH_LINEPATH; CONVEX_CONVEX_HULL] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONVEX_HULL_3; IN_ELIM_THM; NOT_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:real`; `v:real`; `w:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `p0 - b = Cx v + Cx(v + w) * t` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_CMUL; CX_ADD] THEN
        UNDISCH_TAC `u + v + w = &1` THEN
        DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_ADD] THEN
        CONV_TAC COMPLEX_RING;
        DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LC_COMB
                                    (ASSUME `t IN upper_halfplane`)]) THEN
        ASM_REAL_ARITH_TAC];
      SIMP_TAC[PATH_IMAGE_JOIN; PATHSTART_JOIN; PATHFINISH_JOIN;
               PATHSTART_LINEPATH; PATHFINISH_LINEPATH;
               PATH_IMAGE_LINEPATH; UNION_SUBSET] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN
      SIMP_TAC[CONVEX_CONVEX_HULL; HULL_INC; IN_INSERT]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`Cx(&2) * Cx pi * ii * winding_number(pgram b t,p0) =
     jj b (b + Cx(&1)) + jj (b + Cx(&1)) (b + Cx(&1) + t) +
     jj (b + Cx(&1) + t) (b + t) + jj (b + t) b`;
    `Cx(&2) * Cx pi * ii *
     winding_number(linepath(b,b + Cx(&1)) ++
                    linepath(b + Cx(&1),b + Cx(&1) + t) ++
                    linepath(b + Cx(&1) + t,b),p0) =
     jj b (b + Cx(&1)) + jj (b + Cx(&1)) (b + Cx(&1) + t) +
     jj (b + Cx(&1) + t) b`;
    `Cx(&2) * Cx pi * ii *
     winding_number(linepath(b,b + Cx(&1) + t) ++
                    linepath(b + Cx(&1) + t,b + t) ++
                    linepath(b + t,b),p0) =
     jj b (b + Cx(&1) + t) + jj (b + Cx(&1) + t) (b + t) + jj (b + t) b`;
    `jj (b + Cx(&1) + t) b = --(jj b (b + Cx(&1) + t)):complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Cauchy's theorem on a convex set with finitely many removable points.     *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_REMOVABLE_CONVEX = prove
 (`!h s k g.
        open s /\ convex s /\ FINITE k /\
        h holomorphic_on (s DIFF k) /\
        (!p. p IN k ==> ?l. (h --> l) (at p)) /\
        valid_path g /\ pathfinish g = pathstart g /\
        path_image g SUBSET (s DIFF k)
        ==> (h has_path_integral Cx(&0)) g`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h' = \z:complex. if z IN k then (@l. ((h:complex->complex) --> l)
                                                 (at z))
                                else h z` THEN
  SUBGOAL_THEN `!z. ~(z IN k) ==> (h':complex->complex) z = h z`
  ASSUME_TAC THENL [EXPAND_TAC "h'" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `open(s DIFF k:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_DIFF THEN ASM_SIMP_TAC[FINITE_IMP_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN s DIFF k ==> ?f'. (h' has_complex_derivative f') (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `h holomorphic_on (s DIFF k)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f':complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`h:complex->complex`; `s DIFF k:complex->bool`] THEN
    ASM_SIMP_TAC[IN_DIFF];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
  EXISTS_TAC `h':complex->complex` THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
  MAP_EVERY EXISTS_TAC [`s:complex->bool`; `k:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(z:complex) IN k` THENL
     [ALL_TAC;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
      ASM_SIMP_TAC[IN_DIFF]] THEN
    REWRITE_TAC[CONTINUOUS_AT] THEN
    SUBGOAL_THEN `(h --> (h':complex->complex) z) (at z)` MP_TAC THENL
     [EXPAND_TAC "h'" THEN ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`z:complex`; `k:complex->bool`] FINITE_SET_AVOID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "avoid"))) THEN
    DISCH_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`h:complex->complex`; `d:real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    DISCH_TAC THEN REMOVE_THEN "avoid" (MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[DIST_NZ] THEN
    MP_TAC(ISPECL [`z:complex`; `w:complex`] DIST_SYM) THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    REWRITE_TAC[complex_differentiable] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_DIFF] THEN
    ASM_MESON_TAC[INTERIOR_SUBSET; SUBSET];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Zeros of wp - c: no accumulation, finiteness, and local factorization.    *)
(* ------------------------------------------------------------------------- *)

let WP_POLE_LIM = prove
 (`!t c. t IN upper_halfplane
  ==> ((\z. z pow 2 * (wp t z - c)) --> Cx(&1)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WP_SUB_INV_LIM_0) THEN
  SUBGOAL_THEN `((\z. z pow 2) --> Cx(&0)) (at (Cx(&0)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN REWRITE_TAC[LIM_AT_ID; ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC `\z. Cx(&1) + z pow 2 * (wp t z - inv(z pow 2)) - c *
    z pow 2` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&1) = Cx(&1) + Cx(&0) * Cx(&0) - c * Cx(&0)`
   (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LIM_CONST]);;

let WP_NE_NEAR_0 = prove
 (`!t c. t IN upper_halfplane
         ==> ?d. &0 < d /\
                 !z. ~(z = Cx(&0)) /\ norm z < d
                     ==> ~(z IN lattice t) /\ ~(wp t z = c)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPECL [`t:complex`; `c:complex`] WP_POLE_LIM) THEN
  ASM_REWRITE_TAC[LIM_AT; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 (inv(eisK t))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0; COMPLEX_SUB_REFL;
                    COMPLEX_MUL_RZERO; COMPLEX_SUB_LZERO; NORM_NEG;
                    COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_REFL]]);;

let WP_NE_NEAR_LATTICE = prove
 (`!t c w. t IN upper_halfplane /\ w IN lattice t
           ==> ?d. &0 < d /\
                   !z. ~(z = w) /\ norm(z - w) < d
                       ==> ~(z IN lattice t) /\ ~(wp t z = c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `c:complex`] WP_NE_NEAR_0) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z - w:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z = (z - w) + w:complex` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_TRANSLATE; WP_PERIODIC]);;

let LATTICE_BOUNDED_FINITE = prove
 (`!t s. t IN upper_halfplane /\ bounded s ==> FINITE(s INTER lattice t)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
    REWRITE_RULE[BOUNDED_POS]) THEN
  MP_TAC(SPEC `eisK t * B` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (mf_lat t) {x:int#int | max (abs(FST x)) (abs(SND x)) <= &N}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_INT_BOX_MAX] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_LATTICE; IN_IMAGE] THEN
  X_GEN_TAC `z:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:int#int`)) THEN
  EXISTS_TAC `x:int#int` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(SPECL [`t:complex`; `x:int#int`] LAT_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `norm(mf_lat t x) <= B` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
              GSYM int_le] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[int_le; int_of_num_th] THEN
  REWRITE_TAC[int_max_th; int_abs_th] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eisK t * norm(mf_lat t x)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eisK t * B` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE]);;

let WP_SUB_CONST_HOLOMORPHIC = prove
 (`!t c. t IN upper_halfplane
         ==> (\w. wp t w - c) holomorphic_on ((:complex) DIFF lattice t)`,
  SIMP_TAC[HOLOMORPHIC_ON_SUB; ETA_AX; WP_HOLOMORPHIC; HOLOMORPHIC_ON_CONST]);;

let WP_ZEROS_FINITE = prove
 (`!t c s. t IN upper_halfplane /\ compact s
           ==> FINITE {z | z IN s /\ ~(z IN lattice t) /\ wp t z = c}`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[GSYM INFINITE]) THEN
  MP_TAC(SPEC `{z | z IN s /\ ~(z IN lattice t) /\ wp t z = c}`
    (REWRITE_RULE[COMPACT_EQ_BOLZANO_WEIERSTRASS]
      (ASSUME `compact(s:complex->bool)`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `w IN lattice t` THENL
   [MP_TAC(SPECL [`t:complex`; `c:complex`; `w:complex`]
      WP_NE_NEAR_LATTICE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `w limit_point_of {z | z IN s /\ ~(z IN lattice t) /\ wp t z = c}` THEN
    REWRITE_TAC[LIMPT_APPROACHABLE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[dist] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. wp t z - c`; `(:complex) DIFF lattice t`;
                 `{z | z IN s /\ ~(z IN lattice t) /\ wp t z = c}`;
                 `w:complex`] ANALYTIC_CONTINUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONNECTED_LATTICE_COMPLEMENT;
                 WP_SUB_CONST_HOLOMORPHIC; IN_DIFF; IN_UNIV;
                   COMPLEX_SUB_0] THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_DIFF; IN_UNIV; COMPLEX_SUB_0]) THEN
  MP_TAC(SPECL [`t:complex`; `c + Cx(&1)`] WP_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:complex`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let WP_ZERO_FACTOR = prove
 (`!t c z. t IN upper_halfplane /\ ~(z IN lattice t) /\ wp t z = c
           ==> ?g r n. 0 < n /\ &0 < r /\
                       ball(z,r) SUBSET (:complex) DIFF lattice t /\
                       g holomorphic_on ball(z,r) /\
                       (!w. w IN ball(z,r)
                            ==> wp t w - c = (w - z) pow n * g w) /\
                       (!w. w IN ball(z,r) ==> ~(g w = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`\w. wp t w - c`;
     `(:complex) DIFF lattice t`; `z:complex`]
     HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT)) THEN
  ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONNECTED_LATTICE_COMPLEMENT;
               WP_SUB_CONST_HOLOMORPHIC; IN_DIFF; IN_UNIV;
               COMPLEX_SUB_REFL] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:complex`) THEN
  MP_TAC(SPECL [`t:complex`; `c + Cx(&1)`] WP_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative at a zero and at the pole 0.                   *)
(* ------------------------------------------------------------------------- *)

let FACTOR_DERIVATIVE = prove
 (`!g g' x z n.
        (g has_complex_derivative g') (at x)
        ==> ((\w. (w - z) pow n * g w) has_complex_derivative
             (Cx(&n) * (x - z) pow (n - 1) * g x + (x - z) pow n *
               g')) (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. (w - z) pow n`;
                 `Cx(&n) * (x - z) pow (n - 1)`;
                 `g:complex->complex`; `g':complex`; `x:complex`]
        HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\w:complex. w - z`; `Cx(&1)`; `x:complex`; `n:num`]
      HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `a = b ==> (f has_complex_derivative a) net
                ==> (f has_complex_derivative b) net`) THEN
    CONV_TAC COMPLEX_RING]);;

let HOLOMORPHIC_LIM_AT = prove
 (`!f s z. open s /\ f holomorphic_on s /\ z IN s ==> (f --> f z) (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]);;

let WP_LOGDERIV_ZERO = prove
 (`!t c z. t IN upper_halfplane /\ ~(z IN lattice t) /\ wp t z = c
           ==> ?n. 0 < n /\ (wpd t z = Cx(&0) ==> 2 <= n) /\
                   ?l. ((\w. wpd t w / (wp t w - c) - Cx(&n) / (w - z)) --> l)
                       (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `c:complex`; `z:complex`] WP_ZERO_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `n:num` num_CASES) THENL [ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ball(z,r)
        ==> (g has_complex_derivative complex_derivative g w) (at w)`
  ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    UNDISCH_TAC `g holomorphic_on ball(z,r)` THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; complex_differentiable];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ball(z,r)
        ==> wpd t w = Cx(&(SUC m)) * (w - z) pow m * g w +
                      (w - z) pow (SUC m) * complex_derivative g w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    EXISTS_TAC `\w. wp t w - c` THEN EXISTS_TAC `w:complex` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_SUB_RZERO] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST; ETA_AX] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WP THEN ASM SET_TAC[];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\w. (w - z) pow (SUC m) * g w`; `ball(z:complex,r)`] THEN
      ASM_SIMP_TAC[OPEN_BALL] THEN
      MP_TAC(ISPECL [`g:complex->complex`; `complex_derivative g w`;
                     `w:complex`; `z:complex`; `SUC m`] FACTOR_DERIVATIVE) THEN
      ASM_SIMP_TAC[SUC_SUB1]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `m = 0` THENL
     [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL; COMPLEX_SUB_REFL; complex_pow;
                    COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RID] THEN
    REWRITE_TAC[GSYM ONE; COMPLEX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  EXISTS_TAC `complex_derivative g z / g z` THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`\w. complex_derivative g w / g w`; `r:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `w IN ball(z:complex,r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w - z = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_TAC THEN
      UNDISCH_TAC `&0 < dist(w:complex,z)` THEN
      ASM_REWRITE_TAC[DIST_REFL; REAL_LT_REFL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[complex_pow] THEN
    SUBGOAL_THEN `~((w - z) pow m = Cx(&0)) /\ ~(g(w:complex) = Cx(&0))`
    MP_TAC THENL [ASM_SIMP_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(w - z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_SIMP_TAC[CENTRE_IN_BALL] THEN
    CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_LIM_AT THEN
    EXISTS_TAC `ball(z:complex,r)` THEN
    ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; HOLOMORPHIC_COMPLEX_DERIVATIVE;
                 ETA_AX]]);;

let WP_LOGDERIV_POLE = prove
 (`!t c. t IN upper_halfplane
         ==> ?l. ((\w. wpd t w / (wp t w - c) + Cx(&2) / w) --> l)
                 (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  ABBREV_TAC
   `G = \w. if w = Cx(&0) then Cx(&1) else w pow 2 * (wp t w - c)` THEN
  ABBREV_TAC `r = inv(eisK t)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN ball(Cx(&0),r) DIFF {Cx(&0)} ==> ~(w IN lattice t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_BALL_CX0; IN_SING] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`t:complex`; `w:complex`] NEAR_ZERO_NOT_IN_LATTICE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ball(Cx(&0),r) DIFF {Cx(&0)})` ASSUME_TAC THENL
   [SIMP_TAC[OPEN_DIFF; OPEN_BALL; CLOSED_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ball(Cx(&0),r) DIFF {Cx(&0)}
        ==> ((\w. w pow 2 * (wp t w - c)) has_complex_derivative
             (Cx(&2) * w * (wp t w - c) + w pow 2 * wpd t w)) (at w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:complex`; `w:complex`] HAS_COMPLEX_DERIVATIVE_WP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\w:complex. w pow 2`; `Cx(&2) * w`;
                   `\w. wp t w - c`; `wpd t w`; `w:complex`]
      HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        CONV_TAC COMPLEX_RING;
        GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_SUB_RZERO] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
        ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST; ETA_AX]];
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[]
       `a = b ==> (f has_complex_derivative a) net
                  ==> (f has_complex_derivative b) net`) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:complex->complex) holomorphic_on ball(Cx(&0),r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NO_ISOLATED_SINGULARITY THEN EXISTS_TAC `{Cx(&0)}` THEN
    REWRITE_TAC[OPEN_BALL; FINITE_SING] THEN
    SUBGOAL_THEN
     `(G:complex->complex) holomorphic_on ball(Cx(&0),r) DIFF {Cx(&0)}`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN X_GEN_TAC `w:complex` THEN
      DISCH_TAC THEN
      EXISTS_TAC `Cx(&2) * w * (wp t w - c) + w pow 2 * wpd t w` THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC [`\w. w pow 2 * (wp t w - c)`;
                            `ball(Cx(&0),r) DIFF {Cx(&0)}`] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "G" THEN SIMP_TAC[IN_DIFF; IN_SING];
      ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w = Cx(&0)` THENL
     [ASM_REWRITE_TAC[CONTINUOUS_AT] THEN
      SUBGOAL_THEN `(G:complex->complex)(Cx(&0)) = Cx(&1)` SUBST1_TAC THENL
       [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`\w. w pow 2 * (wp t w - c)`; `&1`] THEN
      ASM_SIMP_TAC[WP_POLE_LIM; REAL_LT_01] THEN
      X_GEN_TAC `v:complex` THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_INTERIOR THEN
      EXISTS_TAC `ball(Cx(&0),r) DIFF {Cx(&0)}` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; INTERIOR_OPEN] THEN
      ASM_REWRITE_TAC[IN_DIFF; IN_SING]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `c:complex`] WP_NE_NEAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `complex_derivative G (Cx(&0)) / G(Cx(&0))` THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`\w. complex_derivative G w / G w`; `min r d`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `w IN ball(Cx(&0),r) DIFF {Cx(&0)}` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_DIFF; IN_BALL_CX0; IN_SING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_derivative G w = Cx(&2) * w * (wp t w - c) + w pow 2 * wpd t w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC [`\w. w pow 2 * (wp t w - c)`;
                            `ball(Cx(&0),r) DIFF {Cx(&0)}`] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "G" THEN SIMP_TAC[IN_DIFF; IN_SING];
      ALL_TAC] THEN
    SUBGOAL_THEN `(G:complex->complex) w = w pow 2 * (wp t w - c)`
    SUBST1_TAC THENL [EXPAND_TAC "G" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(wp t w - c = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_LIM_AT THEN
      EXISTS_TAC `ball(Cx(&0),r)` THEN
      ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; HOLOMORPHIC_COMPLEX_DERIVATIVE;
                   ETA_AX];
      MATCH_MP_TAC HOLOMORPHIC_LIM_AT THEN
      EXISTS_TAC `ball(Cx(&0),r)` THEN
      ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL];
      EXPAND_TAC "G" THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* Choosing a generic parallelogram.                                         *)
(* ------------------------------------------------------------------------- *)

let REAL_AVOID_FINITE = prove
 (`!X. FINITE X ==> ?u. --(&1) < u /\ u < &0 /\ ~(u IN X)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `N = CARD(X:real->bool)` THEN
  SUBGOAL_THEN
   `~(IMAGE (\k. --(&(k + 1) / &(N + 2))) {k | k <= N} SUBSET X)`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`IMAGE (\k. --(&(k + 1) / &(N + 2))) {k | k <= N}`;
                   `X:real->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[NOT_LE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o rand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; CARD_NUMSEG_LE; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(&(N + 2) = &0)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `--(&(i + 1) / &(N + 2)) = --(&(j + 1) / &(N + 2))` THEN
      ASM_SIMP_TAC[REAL_EQ_NEG2;
                   REAL_FIELD `~(d = &0) ==> (a / d = b / d <=> a = b)`] THEN
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NOT_FORALL_THM;
                NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `--(&(k + 1) / &(N + 2))` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < &(N + 2)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_LT_NEG2; REAL_NEG_LT0] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_MUL_LID;
                 REAL_MUL_LZERO; REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC]);;

let FINITE_POS_LOWER = prove
 (`!s:A->bool f. FINITE s /\ (!x. x IN s ==> &0 < f x)
                 ==> ?d. &0 < d /\ !x. x IN s ==> d <= f x`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:A->real` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d ((f:A->real) a)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
  ASM_MESON_TAC[]);;

let PGRAM_BASE_CHOICE = prove
 (`!t S. t IN upper_halfplane /\ FINITE S
         ==> ?b. Cx(&0) IN pint b t /\
                 pset b t SUBSET ball(Cx(&0),&2 + &2 * norm t) /\
                 (!w. w IN lattice t /\ w IN pint b t ==> w = Cx(&0)) /\
                 (!z. z IN S ==> (z IN pset b t <=> z IN pint b t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (lcx t) S UNION IMAGE (\z. lcx t z - &1) S`
    REAL_AVOID_FINITE) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `IMAGE (lcy t) S UNION IMAGE (\z. lcy t z - &1) S`
    REAL_AVOID_FINITE) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Cx u + Cx v * t` THEN
  SUBGOAL_THEN `!z. lcx t (z - (Cx u + Cx v * t)) = lcx t z - u /\
                    lcy t (z - (Cx u + Cx v * t)) = lcy t z - v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LC_LINEAR; LC_COMB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[pint; pset; IN_ELIM_THM; SUBSET; IN_BALL_CX0] THEN
  SUBGOAL_THEN `lcx t (Cx(&0)) = &0 /\ lcy t (Cx(&0)) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[lcx; lcy; RE_CX; IM_CX; real_div; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP LC_DECOMP) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `abs(lcx t z) + abs(lcy t z) * norm(t:complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(x:complex) <= a /\ norm(y) <= b ==> norm(x + y) <= a + b`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_LE_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs x < &1 /\ y * n <= n /\ &0 <= n ==> abs x + y * n < &2 +
       &2 * n`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_LATTICE; IMP_CONJ; LEFT_IMP_EXISTS_THM;
     FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:complex`; `m:int`; `n:int`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LC_LAT] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `m:int = &0 /\ n:int = &0` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[int_eq; int_of_num_th] THEN CONJ_TAC THEN
      MATCH_MP_TAC(MESON[REAL_ABS_INTEGER_LEMMA; REAL_NOT_LE]
       `!x. integer x /\ abs x < &1 ==> x = &0`) THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[LAT_ZERO]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(u = lcx t z) /\ ~(u = lcx t z - &1) /\
                  ~(v = lcy t z) /\ ~(v = lcy t z - &1)`
    MP_TAC THENL [REPEAT CONJ_TAC THEN ASM SET_TAC[]; REAL_ARITH_TAC]]);;

let PGRAM_REPRESENTATIVE = prove
 (`!b t z. t IN upper_halfplane ==> ?w. w IN lattice t /\ z - w IN pset b t`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `mf_lat t (int_of_real(floor(lcy t z - lcy t b)),
                     int_of_real(floor(lcx t z - lcx t b)))` THEN
  REWRITE_TAC[LAT_IN_LATTICE; pset; IN_ELIM_THM; LC_LINEAR] THEN
  ASM_SIMP_TAC[LC_LAT; REAL_OF_INT_OF_REAL; FLOOR] THEN
  MP_TAC(SPEC `lcx t z - lcx t b` FLOOR) THEN
  MP_TAC(SPEC `lcy t z - lcy t b` FLOOR) THEN REAL_ARITH_TAC);;

let PGRAM_POLE_INTEGRAL = prove
 (`!b t p. t IN upper_halfplane /\ p IN pint b t
           ==> ((\w. inv(w - p)) has_path_integral (Cx(&2) * Cx pi * ii))
               (pgram b t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pgram b t`; `p:complex`]
    HAS_PATH_INTEGRAL_WINDING_NUMBER) THEN
  ASM_SIMP_TAC[PGRAM_WINDING; VALID_PATH_PGRAM; COMPLEX_MUL_RID;
               complex_div; COMPLEX_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`] PGRAM_IMAGE_BOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let PGRAM_LOGDERIV_INTEGRAL = prove
 (`!b t c. t IN upper_halfplane /\
           (!z. z IN path_image(pgram b t)
                ==> ~(z IN lattice t) /\ ~(wp t z = c))
           ==> ((\w. wpd t w / (wp t w - c)) has_path_integral Cx(&0))
               (pgram b t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PGRAM_PERIODIC_INTEGRAL THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `(:complex) DIFF lattice t` THEN
      ASM_SIMP_TAC[WPD_HOLOMORPHIC; ETA_AX] THEN ASM SET_TAC[];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `(:complex) DIFF lattice t` THEN
      ASM_SIMP_TAC[WP_SUB_CONST_HOLOMORPHIC] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[COMPLEX_SUB_0]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z IN lattice t)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN
      ONCE_REWRITE_TAC[ISPECL [`b + t:complex`; `b:complex`]
        (CONJUNCT1 SEGMENT_SYM)] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&1) + z = z + Cx(&1)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[WP_PERIODIC; WPD_PERIODIC; ONE_IN_LATTICE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z IN lattice t)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      REWRITE_TAC[PATH_IMAGE_PGRAM; IN_UNION] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `t + z = z + t:complex` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[WP_PERIODIC; WPD_PERIODIC; T_IN_LATTICE]]);;

(* ------------------------------------------------------------------------- *)
(* The argument principle on the parallelogram.                              *)
(* ------------------------------------------------------------------------- *)

let PGRAM_POLES_INTEGRAL = prove
 (`!b t Z (ord:complex->num).
        t IN upper_halfplane /\ FINITE Z /\ Z SUBSET pint b t
        ==> ((\w. vsum Z (\z. Cx(&(ord z)) / (w - z))) has_path_integral
             (Cx(&(nsum Z ord)) * Cx(&2) * Cx pi * ii)) (pgram b t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&(nsum Z ord)) * Cx(&2) * Cx pi * ii =
    vsum Z (\z. Cx(&((ord:complex->num) z)) * (Cx(&2) * Cx pi * ii))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_CX; REAL_OF_NUM_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[complex_div] THEN MATCH_MP_TAC
    HAS_PATH_INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC PGRAM_POLE_INTEGRAL THEN ASM SET_TAC[]);;

let PGRAM_ZERO_POLE_INTEGRAL = prove
 (`!b t. t IN upper_halfplane /\ Cx(&0) IN pint b t
         ==> ((\w. Cx(&2) / w) has_path_integral
              (Cx(&2) * Cx(&2) * Cx pi * ii)) (pgram b t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_LMUL THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`; `Cx(&0)`] PGRAM_POLE_INTEGRAL) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; ETA_AX]);;

let CONTINUOUS_AT_INV_SHIFT = prove
 (`!z p c. ~(p = z) ==> (\w. c / (w - z)) continuous at p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN
  REWRITE_TAC[CONTINUOUS_CONST; NETLIMIT_AT] THEN
  ASM_SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_AT_ID; CONTINUOUS_CONST;
               COMPLEX_SUB_0]);;

let WP_ARGUMENT_PRINCIPLE = prove
 (`!t c b Z ord lm l0 U.
        t IN upper_halfplane /\ FINITE Z /\ open U /\ convex U /\
            pset b t SUBSET U /\
        Cx(&0) IN pint b t /\ Z SUBSET pint b t /\
        (!z. z IN Z ==> ~(z IN lattice t)) /\
        (!w. w IN U /\ ~(w IN Z) /\ ~(w = Cx(&0))
             ==> ~(w IN lattice t) /\ ~(wp t w = c)) /\
        (!z. z IN Z
             ==> ((\w. wpd t w / (wp t w - c) - Cx(&(ord z)) / (w - z))
                  --> lm z) (at z)) /\
        ((\w. wpd t w / (wp t w - c) + Cx(&2) / w) --> l0) (at (Cx(&0)))
        ==> nsum Z ord = 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Zlat")
   (CONJUNCTS_THEN2 (LABEL_TAC "Ugood")
   (CONJUNCTS_THEN2 (LABEL_TAC "limZ") (LABEL_TAC "lim0"))))))))))) THEN
  SUBGOAL_THEN `~(Cx(&0) IN Z)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "Zlat" (MP_TAC o SPEC `Cx(&0)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ZERO_IN_LATTICE]];
    ALL_TAC] THEN
  ABBREV_TAC `k = Cx(&0) INSERT Z` THEN
  SUBGOAL_THEN `FINITE(k:complex->bool) /\ k SUBSET pint b t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `path_image(pgram b t) SUBSET U DIFF k` ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:complex`; `t:complex`] PGRAM_IMAGE_BOUNDARY) THEN
    MAP_EVERY UNDISCH_TAC [`pset b t SUBSET U`; `k SUBSET pint b t`] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN U DIFF k
        ==> ~(w IN lattice t) /\ ~(wp t w = c) /\ ~(w = Cx(&0)) /\ ~(w IN Z)`
  (LABEL_TAC "Wgood") THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_DIFF; IN_INSERT; DE_MORGAN_THM] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Ugood" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(U DIFF k:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_DIFF THEN ASM_SIMP_TAC[FINITE_IMP_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `U DIFF k SUBSET (:complex) DIFF lattice t` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV] THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN USE_THEN "Wgood" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_DIFF]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. wpd t w / (wp t w - c)) holomorphic_on U DIFF k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `(:complex) DIFF lattice t` THEN
      ASM_SIMP_TAC[WPD_HOLOMORPHIC; ETA_AX];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `(:complex) DIFF lattice t` THEN
      ASM_SIMP_TAC[WP_SUB_CONST_HOLOMORPHIC];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      USE_THEN "Wgood" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[COMPLEX_SUB_0]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`; `c:complex`]
    PGRAM_LOGDERIV_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:complex) IN U DIFF k` ASSUME_TAC THENL
     [MP_TAC(ASSUME `path_image(pgram b t) SUBSET U DIFF k`) THEN
      UNDISCH_TAC `w IN path_image(pgram b t)` THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "Wgood" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_TAC] THEN
  ABBREV_TAC
   `h = \w. wpd t w / (wp t w - c) - vsum Z (\z. Cx(&(ord z)) / (w - z)) +
            Cx(&2) / w` THEN
  SUBGOAL_THEN `(h has_path_integral Cx(&0)) (pgram b t)` ASSUME_TAC THENL
   [MATCH_MP_TAC CAUCHY_REMOVABLE_CONVEX THEN
    MAP_EVERY EXISTS_TAC [`U:complex->bool`; `k:complex->bool`] THEN
    ASM_REWRITE_TAC[VALID_PATH_PGRAM; PGRAM_CLOSED] THEN CONJ_TAC THENL
     [EXPAND_TAC "h" THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_SUB_0] THEN
        SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                 HOLOMORPHIC_ON_CONST] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        USE_THEN "Wgood" (MP_TAC o SPEC `w:complex`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((z:complex) IN Z)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        USE_THEN "Wgood" (MP_TAC o SPEC `w:complex`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      X_GEN_TAC `p:complex` THEN EXPAND_TAC "k" THEN
        REWRITE_TAC[IN_INSERT] THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
       [EXISTS_TAC
         `l0 - vsum Z (\z. Cx(&(ord z)) / (Cx(&0) - z))` THEN
        MATCH_MP_TAC LIM_TRANSFORM_AT THEN
        EXISTS_TAC
         `\w. (wpd t w / (wp t w - c) + Cx(&2) / w) -
              vsum Z (\z. Cx(&(ord z)) / (w - z))` THEN
        EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
         [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
          REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        MATCH_MP_TAC LIM_SUB THEN
        USE_THEN "lim0" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        MATCH_MP_TAC CONTINUOUS_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC CONTINUOUS_AT_INV_SHIFT THEN DISCH_TAC THEN
        UNDISCH_TAC `~(Cx(&0) IN Z)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC
       `lm p - vsum (Z DELETE p) (\z. Cx(&(ord z)) / (p - z)) +
         Cx(&2) / p` THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      EXISTS_TAC
       `\w. (wpd t w / (wp t w - c) - Cx(&(ord p)) / (w - p)) -
            vsum (Z DELETE p) (\z. Cx(&(ord z)) / (w - z)) + Cx(&2) / w` THEN
      EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
        ASM_SIMP_TAC[VSUM_DELETE] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
         [USE_THEN "limZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN
           `(\w. vsum (Z DELETE p) (\z. Cx(&(ord z)) / (w - z)))
            continuous at p`
          MP_TAC THENL [ALL_TAC; REWRITE_TAC[CONTINUOUS_AT]] THEN
          MATCH_MP_TAC CONTINUOUS_VSUM THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
          X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DELETE] THEN DISCH_TAC THEN
          MATCH_MP_TAC CONTINUOUS_AT_INV_SHIFT THEN
          UNDISCH_TAC `(z:complex) IN Z /\ ~(z = p)` THEN MESON_TAC[]];
        REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        MP_TAC(ISPECL [`Cx(&0)`; `p:complex`; `Cx(&2)`]
          CONTINUOUS_AT_INV_SHIFT) THEN
        REWRITE_TAC[COMPLEX_SUB_RZERO; ETA_AX] THEN DISCH_THEN
          MATCH_MP_TAC THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(Cx(&0) IN Z)` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`; `Z:complex->bool`;
                `ord:complex->num`] PGRAM_POLES_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`] PGRAM_ZERO_POLE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `((\w. wpd t w / (wp t w - c)) has_path_integral
     ((Cx(&0) + Cx(&(nsum (Z:complex->bool) ord)) * Cx(&2) * Cx pi * ii) -
      Cx(&2) * Cx(&2) * Cx pi * ii)) (pgram b t)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\w. (h w + vsum Z (\z. Cx(&(ord z)) / (w - z))) - Cx(&2) / w` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_UNIQUE)) THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC PI_NZ THEN MP_TAC II_NZ THEN
  REWRITE_TAC[GSYM CX_INJ; GSYM REAL_OF_NUM_EQ] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The count, for a generic parallelogram.                                   *)
(* ------------------------------------------------------------------------- *)

let PSET_NEIGHBOURHOOD = prove
 (`!b t S. t IN upper_halfplane /\ FINITE S /\
  (!s. s IN S ==> ~(s IN pset b t))
           ==> ?U. open U /\ convex U /\ pset b t SUBSET U /\
                   (!w. w IN U ==> ~(w IN S)) /\
                   (!w. w IN U ==> ?x. x IN pset b t /\ norm(w - x) < &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN S ==> ?e. &0 < e /\ !p. p IN pset b t ==> e <= dist(s,p)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SEPARATE_POINT_CLOSED THEN
    ASM_SIMP_TAC[CLOSED_PSET];
    DISCH_THEN(X_CHOOSE_THEN `dd:complex->real` (LABEL_TAC "dd") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  MP_TAC(ISPECL [`S:complex->bool`; `dd:complex->real`] FINITE_POS_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dd" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dlow"))) THEN
  EXISTS_TAC
   `{x + y:complex | x IN pset b t /\ y IN ball(Cx(&0),min d (&1))}` THEN
  SIMP_TAC[OPEN_SUMS; OPEN_BALL; CONVEX_SUMS; CONVEX_PSET; CONVEX_BALL] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL_CX0] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:complex`; `Cx(&0)`] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_0; REAL_LT_MIN; REAL_LT_01];
    X_GEN_TAC `w:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:complex` (X_CHOOSE_THEN `y:complex`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "dd" (MP_TAC o SPEC `x + y:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:complex` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[dist; COMPLEX_RING `(x + y) - x:complex = y`] THEN
    USE_THEN "dlow" (MP_TAC o SPEC `x + y:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `norm(y:complex) < min d (&1)` THEN REAL_ARITH_TAC;
    X_GEN_TAC `w:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:complex` (X_CHOOSE_THEN `y:complex`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x:complex` THEN
    ASM_REWRITE_TAC[COMPLEX_RING `(x + y) - x:complex = y`] THEN
    UNDISCH_TAC `norm(y:complex) < min d (&1)` THEN REAL_ARITH_TAC]);;

let WP_ZERO_COUNT = prove
 (`!t c. t IN upper_halfplane
         ==> ?b Z ord.
               FINITE Z /\
               (!z. z IN Z <=>
                    z IN pint b t /\ ~(z IN lattice t) /\ wp t z = c) /\
               (!z. ~(z IN lattice t) /\ wp t z = c
                    ==> ?w. w IN lattice t /\ z - w IN Z) /\
               (!z. z IN Z
                    ==> 0 < ord z /\ (wpd t z = Cx(&0) ==> 2 <= ord z)) /\
               nsum Z ord = 2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = &3 + &2 * norm(t:complex)` THEN
  ABBREV_TAC
   `S0 = {z | z IN cball(Cx(&0),R) /\ ~(z IN lattice t) /\ wp t z = c}` THEN
  ABBREV_TAC `S1 = cball(Cx(&0),R) INTER lattice t` THEN
  SUBGOAL_THEN
   `!z. z IN S0 <=> z IN cball(Cx(&0),R) /\ ~(z IN lattice t) /\ wp t z = c`
  (LABEL_TAC "S0def") THENL
   [EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN S1 <=> z IN cball(Cx(&0),R) /\ z IN lattice t`
  (LABEL_TAC "S1def") THENL
   [EXPAND_TAC "S1" THEN REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S0:complex->bool) /\ FINITE(S1:complex->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S0"; "S1"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC WP_ZEROS_FINITE THEN ASM_REWRITE_TAC[COMPACT_CBALL];
      MATCH_MP_TAC LATTICE_BOUNDED_FINITE THEN
      ASM_REWRITE_TAC[BOUNDED_CBALL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `S0 UNION S1:complex->bool`]
    PGRAM_BASE_CHOICE) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "latpint") (LABEL_TAC "SS"))))) THEN
  SUBGOAL_THEN `pset b t SUBSET cball(Cx(&0),R)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ball(Cx(&0),&2 + &2 * norm(t:complex))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[SUBSET; IN_BALL; IN_CBALL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`] PINT_SUBSET_PSET) THEN DISCH_TAC THEN
  ABBREV_TAC `Z = {z | z IN pint b t /\ ~(z IN lattice t) /\ wp t z = c}` THEN
  SUBGOAL_THEN `!z. z IN Z <=> z IN pint b t /\ ~(z IN lattice t)
    /\ wp t z = c`
  (LABEL_TAC "Zdef") THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(Z:complex->bool) SUBSET S0` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:complex` THEN
    USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "S0def" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `pint b t SUBSET pset b t`) THEN
    MP_TAC(ASSUME `pset b t SUBSET cball(Cx(&0),R)`) THEN
    UNDISCH_TAC `z IN pint b t` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Z:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S0:complex->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Z SUBSET pint b t` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN (S0 UNION S1) DIFF (Cx(&0) INSERT Z) ==> ~(s IN pset b t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:complex` THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; DE_MORGAN_THM] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `s IN pint b t` ASSUME_TAC THENL
     [USE_THEN "SS" (MP_TAC o SPEC `s:complex`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])];
      ALL_TAC] THEN
    UNDISCH_TAC `(s:complex) IN S0 UNION S1` THEN REWRITE_TAC[IN_UNION] THEN
    USE_THEN "S0def" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "S1def" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THENL
     [UNDISCH_TAC `~((s:complex) IN Z)` THEN
      USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(s = Cx(&0))` THEN REWRITE_TAC[] THEN
      USE_THEN "latpint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:complex`; `t:complex`;
                `(S0 UNION S1) DIFF (Cx(&0) INSERT Z)`]
                  PSET_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF; FINITE_UNION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Uavoid")
       (LABEL_TAC "Unear")))))) THEN
  SUBGOAL_THEN
   `!w. w IN U /\ ~(w IN Z) /\ ~(w = Cx(&0))
        ==> ~(w IN lattice t) /\ ~(wp t w = c)`
  (LABEL_TAC "Ugood") THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `w IN cball(Cx(&0),R)` ASSUME_TAC THENL
     [USE_THEN "Unear" (MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x IN ball(Cx(&0),&2 + &2 * norm(t:complex))` MP_TAC THENL
       [MP_TAC(ASSUME
         `pset b t SUBSET ball(Cx(&0),&2 + &2 * norm(t:complex))`) THEN
        UNDISCH_TAC `x IN pset b t` THEN SET_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "R" THEN
      REWRITE_TAC[IN_BALL_CX0; IN_CBALL; dist; COMPLEX_SUB_LZERO;
        NORM_NEG] THEN
      UNDISCH_TAC `norm(w - x:complex) < &1` THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    USE_THEN "Uavoid" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_DIFF; IN_UNION; IN_INSERT] THEN
    USE_THEN "S0def" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "S1def" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN Z
        ==> ?n. 0 < n /\ (wpd t z = Cx(&0) ==> 2 <= n) /\
                ?l. ((\w. wpd t w / (wp t w - c) - Cx(&n) / (w - z)) --> l)
                    (at z)`
  MP_TAC THENL
   [X_GEN_TAC `z:complex` THEN USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN MATCH_MP_TAC WP_LOGDERIV_ZERO THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ord:complex->num`
     (X_CHOOSE_THEN `lm:complex->complex` (LABEL_TAC "ord")) o
     REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
       SKOLEM_THM])] THEN
  MP_TAC(SPECL [`t:complex`; `c:complex`] WP_LOGDERIV_POLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l0:complex`) THEN
  MAP_EVERY EXISTS_TAC [`b:complex`; `Z:complex->bool`;
    `ord:complex->num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    USE_THEN "Zdef" ACCEPT_TAC;
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`b:complex`; `t:complex`; `z:complex`]
      PGRAM_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(z - w IN lattice t)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LATTICE_SUB_TRANSLATE]; ALL_TAC] THEN
    SUBGOAL_THEN `wp t (z - w) = c` ASSUME_TAC THENL
     [MP_TAC(SPECL [`t:complex`; `z - w:complex`; `w:complex`]
       WP_PERIODIC) THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(z - w) + w:complex = z`] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "SS" (MP_TAC o SPEC `z - w:complex`) THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      USE_THEN "S0def" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `pset b t SUBSET cball(Cx(&0),R)`) THEN
      UNDISCH_TAC `z - w IN pset b t` THEN SET_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "ord" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC WP_ARGUMENT_PRINCIPLE THEN
    MAP_EVERY EXISTS_TAC [`t:complex`; `c:complex`; `b:complex`;
                          `lm:complex->complex`; `l0:complex`;
                          `U:complex->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `z:complex` THEN USE_THEN "Zdef" (fun th -> SIMP_TAC[th]);
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "ord" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the count: wp is 2-to-1 and (wp, wp') is injective.       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_SUB = prove
 (`!t x y. x IN lattice t /\ y IN lattice t ==> x - y IN lattice t`,
  SIMP_TAC[complex_sub; LATTICE_ADD; LATTICE_NEG]);;

let WP_ZERO_REPS = prove
 (`!t z1 z2 u1 u2 w1 w2.
        w1 IN lattice t /\ w2 IN lattice t /\ u1 = z1 - w1 /\ u2 = z2 - w2 /\
        ~(z1 - z2 IN lattice t)
        ==> ~(u1 = u2)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(z1 - z2 IN lattice t)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `z1 - z2:complex = w1 - w2` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`u1:complex = u2`; `u1 = z1 - w1:complex`;
                           `u2 = z2 - w2:complex`] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[LATTICE_SUB]]);;

let WP_THREE_ZEROS = prove
 (`!t z1 z2 z3.
        t IN upper_halfplane /\
        ~(z1 IN lattice t) /\ ~(z2 IN lattice t) /\ ~(z3 IN lattice t) /\
        wp t z2 = wp t z1 /\ wp t z3 = wp t z1 /\
        ~(z1 - z2 IN lattice t) /\ ~(z1 - z3 IN lattice t) /\
        ~(z2 - z3 IN lattice t)
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `wp t z1`] WP_ZERO_COUNT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex` (X_CHOOSE_THEN `Z:complex->bool`
   (X_CHOOSE_THEN `ord:complex->num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "rep")
   (CONJUNCTS_THEN2 (LABEL_TAC "ord") ASSUME_TAC))))))) THEN
  USE_THEN "rep" (MP_TAC o SPEC `z1:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "rep" (MP_TAC o SPEC `z2:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "rep" (MP_TAC o SPEC `z3:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w3:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(z1 - w1 = z2 - w2:complex) /\ ~(z1 - w1 = z3 - w3:complex) /\
                ~(z2 - w2 = z3 - w3:complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC WP_ZERO_REPS THENL
     [MAP_EVERY EXISTS_TAC [`t:complex`; `z1:complex`; `z2:complex`;
                            `w1:complex`; `w2:complex`];
      MAP_EVERY EXISTS_TAC [`t:complex`; `z1:complex`; `z3:complex`;
                            `w1:complex`; `w3:complex`];
      MAP_EVERY EXISTS_TAC [`t:complex`; `z2:complex`; `z3:complex`;
                            `w2:complex`; `w3:complex`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{z1 - w1:complex,z2 - w2,z3 - w3}`; `Z:complex->bool`;
                 `ord:complex->num`] NSUM_SUBSET_SIMPLE) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ord"
   (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `z1 - w1:complex IN Z`)) THEN
  USE_THEN "ord"
   (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `z2 - w2:complex IN Z`)) THEN
  USE_THEN "ord"
   (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `z3 - w3:complex IN Z`)) THEN
  ARITH_TAC);;

let WP_DOUBLE_ZERO = prove
 (`!t z1 z2.
        t IN upper_halfplane /\ ~(z1 IN lattice t) /\ ~(z2 IN lattice t) /\
        wp t z2 = wp t z1 /\ wpd t z1 = Cx(&0) /\ ~(z1 - z2 IN lattice t)
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `wp t z1`] WP_ZERO_COUNT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex` (X_CHOOSE_THEN `Z:complex->bool`
   (X_CHOOSE_THEN `ord:complex->num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "rep")
   (CONJUNCTS_THEN2 (LABEL_TAC "ord") ASSUME_TAC))))))) THEN
  USE_THEN "rep" (MP_TAC o SPEC `z1:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "rep" (MP_TAC o SPEC `z2:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(z1 - w1 = z2 - w2:complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC WP_ZERO_REPS THEN
    MAP_EVERY EXISTS_TAC [`t:complex`; `z1:complex`; `z2:complex`;
                          `w1:complex`; `w2:complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `wpd t (z1 - w1) = Cx(&0)` ASSUME_TAC THENL
   [REWRITE_TAC[complex_sub] THEN ASM_SIMP_TAC[WPD_PERIODIC; LATTICE_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{z1 - w1:complex,z2 - w2}`; `Z:complex->bool`;
                 `ord:complex->num`] NSUM_SUBSET_SIMPLE) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ord"
   (MP_TAC o C MATCH_MP (ASSUME `wpd t (z1 - w1) = Cx(&0)`) o CONJUNCT2 o
    C MATCH_MP (ASSUME `z1 - w1:complex IN Z`)) THEN
  USE_THEN "ord"
   (MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `z2 - w2:complex IN Z`)) THEN
  ARITH_TAC);;

let WPD_ZERO_HALF_PERIOD = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t) /\ wpd t z = Cx(&0)
         ==> Cx(&2) * z IN lattice t`,
  REPEAT STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  MATCH_MP_TAC WP_DOUBLE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`t:complex`; `z:complex`; `--z:complex`] THEN
  ASM_REWRITE_TAC[WP_EVEN; COMPLEX_RING `z - --z = Cx(&2) * z`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LATTICE_NEG) THEN
  ASM_REWRITE_TAC[COMPLEX_NEG_NEG]);;

let WP_TWO_TO_ONE = prove
 (`!t a b. t IN upper_halfplane /\ ~(a IN lattice t) /\ ~(b IN lattice t) /\
           wp t a = wp t b
           ==> a - b IN lattice t \/ a + b IN lattice t`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  SUBGOAL_THEN `~(--a IN lattice t)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP LATTICE_NEG) THEN
    ASM_REWRITE_TAC[COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `Cx(&2) * a IN lattice t` THENL
   [MATCH_MP_TAC WP_DOUBLE_ZERO THEN
    MAP_EVERY EXISTS_TAC [`t:complex`; `a:complex`; `b:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`t:complex`; `a:complex`] WPD_ODD) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `wpd t (--a) = wpd t a` SUBST1_TAC THENL
     [SUBGOAL_THEN `--a = a + --(Cx(&2) * a)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[WPD_PERIODIC; LATTICE_NEG]];
      CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC WP_THREE_ZEROS THEN
    MAP_EVERY EXISTS_TAC [`t:complex`; `a:complex`; `--a:complex`;
                          `b:complex`] THEN
    ASM_REWRITE_TAC[WP_EVEN; COMPLEX_RING `a - --a = Cx(&2) * a`] THEN
    REWRITE_TAC[COMPLEX_RING `--a - b = --(a + b):complex`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP LATTICE_NEG) THEN
    ASM_REWRITE_TAC[COMPLEX_NEG_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Summary: z |-> (wp z, wp' z) is a bijection from (C - L)/L onto the       *)
(* finite points of the curve y^2 = 4 x^3 - g2 x - g3.                       *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_ellcurve_saved_interface;;
