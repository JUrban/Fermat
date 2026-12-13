(* ========================================================================= *)
(* THE LINE OF A SET OF VECTORS OF RANK ONE OVER A DISCRETE VALUATION RING,  *)
(* FROM EXACT EIGEN-EQUATIONS.                                               *)
(*                                                                           *)
(* Let r be a discrete valuation ring, nn a set of vectors of r^2 with a     *)
(* member other than 0, and rho a family of matrices indexed by three sets:  *)
(*   dg  whose matrices map nn into itself,                                  *)
(*   ig  whose matrices fix every member of nn,                              *)
(*   fg  (not empty) whose matrices have determinant e ep and multiply every *)
(*       member of nn by e, where e is neither 0 nor ep.                     *)
(* Then two members of nn are linearly dependent (a matrix that multiplies   *)
(* two independent vectors by e has determinant e e), so there is a matrix   *)
(* P with an invertible determinant whose first column spans a line that     *)
(* contains nn; the matrices of dg map the first column into the line, those *)
(* of ig fix it, those of fg multiply it by e and act on the quotient by     *)
(* the line as ep: rho s x - ep x lies in the line for every vector x        *)
(* (RING_VECTOR_LINE_OF_EIGEN_EQUATIONS_2).                                  *)
(*                                                                           *)
(* This is the exact form of the theorem on the line from congruences        *)
(* (RING_VECTOR_LINE_OF_EIGEN_CONGRUENCES_2, FLT/mg_line_cong.ml); it        *)
(* asks for no unit e - e e, so it also covers a matrix whose two            *)
(* eigenvalues e and ep are congruent modulo the maximal ideal.              *)
(*                                                                           *)
(* RING_VECTOR_SMUL_LCANCEL: over an integral domain a scalar other than 0   *)
(* can be cancelled from an equation between two multiples of vectors.       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_line_exact_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_line_cong.ml";;
type_invention_error := true;;

let mg_line_exact_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Cancelling a scalar from a multiple of a vector.                          *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_SMUL_LCANCEL = prove
 (`!(r:A ring) a (u:A^N) (v:A^N).
        integral_domain r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
        ring_vector r u /\ ring_vector r v /\
        (lambda i. ring_mul r a (u$i)):A^N = (lambda i. ring_mul r a (v$i))
        ==> u = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_OF_EIGEN_EQUATIONS_2 = prove
 (`!(r:A ring) j (nn:A^2->bool) (rho:H->A^2^2) (dg:H->bool) (ig:H->bool)
    (fg:H->bool) e ep.
        DVR r /\ maximal_ideal r j /\
        e IN ring_carrier r /\ ep IN ring_carrier r /\
        ~(e = ring_0 r) /\ ~(e = ep) /\
        (!y. y IN nn ==> ring_vector r y) /\
        (?y. y IN nn /\ ~(y = lambda i. ring_0 r)) /\
        (!s. s IN dg \/ s IN ig \/ s IN fg ==> ring_matrix r (rho s)) /\
        (!s y. s IN dg /\ y IN nn
               ==> ring_matrix_vector_mul r (rho s) y IN nn) /\
        (!s y. s IN ig /\ y IN nn
               ==> ring_matrix_vector_mul r (rho s) y = y) /\
        (?s. s IN fg) /\
        (!s. s IN fg ==> ring_matrix_det r (rho s) = ring_mul r e ep) /\
        (!s y. s IN fg /\ y IN nn
               ==> ring_matrix_vector_mul r (rho s) y =
                   lambda i. ring_mul r e (y$i))
        ==> ?P:A^2^2.
              ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
              (!y. y IN nn ==> y IN ring_vector_line r (lambda i. P$i$1)) /\
              (!s. s IN dg
                   ==> ring_matrix_vector_mul r (rho s) (lambda i. P$i$1) IN
                       ring_vector_line r (lambda i. P$i$1)) /\
              (!s. s IN ig
                   ==> ring_matrix_vector_mul r (rho s) (lambda i. P$i$1) =
                       (lambda i. P$i$1)) /\
              (!s. s IN fg
                   ==> ring_matrix_vector_mul r (rho s) (lambda i. P$i$1) =
                       (lambda i. ring_mul r e (P$i$1))) /\
              (!s x. s IN fg /\ ring_vector r x
                     ==> ((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rho s) x)$i)
                             (ring_mul r ep (x$i))):A^2) IN
                         ring_vector_line r (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["dvr"; "max"; "ec"; "epc"; "enz"; "ene"; "nnv"; "nne"; "mat"; "stab";
    "fixd"; "fgne"; "fdet"; "feig"]) THEN
  USE_THEN "dvr" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  FIRST_ASSUM(LABEL_TAC "dom" o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  (* two members of nn are dependent *)
  SUBGOAL_THEN
   `!(y:A^2) (z:A^2).
        y IN nn /\ z IN nn
        ==> ring_sub r (ring_mul r (y$1) (z$2)) (ring_mul r (y$2) (z$1)) =
            ring_0 r`
  (LABEL_TAC "rk") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "fgne" (X_CHOOSE_THEN `s0:H` ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_vector r (y:A^2) /\ ring_vector r (z:A^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "nnv" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:A^2)$1 IN ring_carrier r /\ y$2 IN ring_carrier r /\
      (z:A^2)$1 IN ring_carrier r /\ z$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector r (z:A^2)` THEN
      UNDISCH_TAC `ring_vector r (y:A^2)` THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s0`; `y:A^2`; `z:A^2`]
      RING_MATRIX_VECTOR_MUL_DET_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "mat" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "feig" (MP_TAC o SPECL [`s0:H`; `y:A^2`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "feig" (MP_TAC o SPECL [`s0:H`; `z:A^2`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fdet" (MP_TAC o SPEC `s0:H`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r (ring_mul r e (ring_sub r e ep))
        (ring_sub r (ring_mul r ((y:A^2)$1) ((z:A^2)$2))
                    (ring_mul r (y$2) (z$1))) = ring_0 r`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN MG_LINE_CONG_RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB;
                   RING_SUB_EQ_0]];
    ALL_TAC] THEN
  (* a member y0 other than 0, its primitive part w, the matrix P *)
  USE_THEN "nne" (X_CHOOSE_THEN `y0:A^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "y0n") (LABEL_TAC "y0z"))) THEN
  USE_THEN "nnv" (fun th ->
    USE_THEN "y0n" (LABEL_TAC "y0v" o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `y0:A^2`]
    DVR_VECTOR_2_PRIMITIVE) THEN
  ANTS_TAC THENL
   [USE_THEN "dvr" (fun t1 -> USE_THEN "max" (fun t2 -> USE_THEN "y0v"
     (fun t3 -> USE_THEN "y0z" (fun t4 -> REWRITE_TAC[t1; t2; t3; t4]))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `w:A^2`
   (mg_line_cong_labels ["ac"; "anz"; "wv"; "wj"; "yaw"]))) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `w:A^2`]
    RING_VECTOR_UNIMODULAR_COLUMN_2) THEN
  ANTS_TAC THENL
   [USE_THEN "max" (fun t2 -> USE_THEN "wv" (fun t3 -> USE_THEN "wj"
     (fun t4 -> ASM_REWRITE_TAC[t2; t3; t4])));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A^2^2`
   (mg_line_cong_labels ["pm"; "pu"; "pw"])) THEN
  EXISTS_TAC `P:A^2^2` THEN
  USE_THEN "pm" (fun t1 -> USE_THEN "pu" (fun t2 -> REWRITE_TAC[t1; t2])) THEN
  SUBGOAL_THEN
   `(w:A^2)$1 IN ring_carrier r /\ w$2 IN ring_carrier r /\
    (y0:A^2)$1 IN ring_carrier r /\ y0$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wv" MP_TAC THEN USE_THEN "y0v" MP_TAC THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* membership in the line of w *)
  SUBGOAL_THEN
   `!v:A^2. ring_vector r v
            ==> (v IN ring_vector_line r (w:A^2) <=>
                 ring_sub r (ring_mul r (w$1) (v$2))
                            (ring_mul r (w$2) (v$1)) = ring_0 r)`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A^2^2`; `v:A^2`]
      IN_RING_VECTOR_LINE_COLUMN_2) THEN
    ANTS_TAC THENL
     [USE_THEN "pm" (fun t1 -> USE_THEN "pu" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2]));
      ALL_TAC] THEN
    USE_THEN "pw" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pw" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  USE_THEN "pw" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(P:A^2^2)$1$1 = (w:A^2)$1 /\ P$2$1 = w$2`
  (CONJUNCTS_THEN2 (LABEL_TAC "p11") (LABEL_TAC "p21")) THENL
   [USE_THEN "pw" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  REMOVE_THEN "pw" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(y0:A^2)$1 = ring_mul r a ((w:A^2)$1) /\ y0$2 = ring_mul r a (w$2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "y01") (LABEL_TAC "y02")) THENL
   [USE_THEN "yaw" SUBST1_TAC THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  (* a vector dependent on y0 lies in the line *)
  SUBGOAL_THEN
   `!v:A^2. ring_vector r v /\
            ring_sub r (ring_mul r ((y0:A^2)$1) (v$2))
                       (ring_mul r (y0$2) (v$1)) = ring_0 r
            ==> v IN ring_vector_line r (w:A^2)`
  (LABEL_TAC "can") THENL
   [X_GEN_TAC `v:A^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vr") MP_TAC) THEN
    USE_THEN "lin" (fun th -> USE_THEN "vr" (fun t ->
      REWRITE_TAC[MATCH_MP th t])) THEN
    USE_THEN "y01" SUBST1_TAC THEN USE_THEN "y02" SUBST1_TAC THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier r /\ v$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "vr" MP_TAC THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r (ring_mul r a ((w:A^2)$1)) ((v:A^2)$2))
                 (ring_mul r (ring_mul r a (w$2)) (v$1)) =
      ring_mul r a
       (ring_sub r (ring_mul r (w$1) (v$2)) (ring_mul r (w$2) (v$1)))`
    SUBST1_TAC THENL [MG_LINE_CONG_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB];
    ALL_TAC] THEN
  (* the matrices of dg map the line to itself *)
  SUBGOAL_THEN
   `!s:H. s IN dg
          ==> ring_matrix_vector_mul r (rho s) (w:A^2) IN
              ring_vector_line r w`
  (LABEL_TAC "cl2") THENL
   [X_GEN_TAC `s:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r ((rho:H->A^2^2) s)` ASSUME_TAC THENL
     [USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "can" MATCH_MP_TAC THEN
    REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    USE_THEN "rk" (MP_TAC o SPECL
     [`y0:A^2`; `ring_matrix_vector_mul r ((rho:H->A^2^2) s) (y0:A^2)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "y0n" ACCEPT_TAC;
        USE_THEN "stab" MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; USE_THEN "y0n" ACCEPT_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul r ((rho:H->A^2^2) s) (y0:A^2) =
      lambda i. ring_mul r a
                 ((ring_matrix_vector_mul r (rho s) (w:A^2))$i)`
    SUBST1_TAC THENL
     [USE_THEN "yaw" SUBST1_TAC THEN
      MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_LMUL THEN
      USE_THEN "ac" (fun t1 -> USE_THEN "wv" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2]));
      ALL_TAC] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    USE_THEN "y01" SUBST1_TAC THEN USE_THEN "y02" SUBST1_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_vector_mul r ((rho:H->A^2^2) s) (w:A^2))$1 IN
      ring_carrier r /\
      (ring_matrix_vector_mul r (rho s) w)$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `w:A^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2];
      ALL_TAC] THEN
    ABBREV_TAC
     `q1 = (ring_matrix_vector_mul r ((rho:H->A^2^2) s) (w:A^2))$1` THEN
    ABBREV_TAC
     `q2 = (ring_matrix_vector_mul r ((rho:H->A^2^2) s) (w:A^2))$2` THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r (ring_mul r a ((w:A^2)$1)) (ring_mul r a q2))
                 (ring_mul r (ring_mul r a (w$2)) (ring_mul r a q1)) =
      ring_mul r (ring_mul r a a)
       (ring_sub r (ring_mul r (w$1) q2) (ring_mul r (w$2) q1)) /\
      ring_sub r (ring_mul r (ring_mul r a (w$1)) q2)
                 (ring_mul r (ring_mul r a (w$2)) q1) =
      ring_mul r a
       (ring_sub r (ring_mul r (w$1) q2) (ring_mul r (w$2) q1))`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THEN MG_LINE_CONG_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB];
    ALL_TAC] THEN
  (* the matrices of ig fix the first column *)
  SUBGOAL_THEN
   `!s:H. s IN ig ==> ring_matrix_vector_mul r (rho s) (w:A^2) = w`
  (LABEL_TAC "cl3") THENL
   [X_GEN_TAC `s:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r ((rho:H->A^2^2) s)` ASSUME_TAC THENL
     [USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_VECTOR_SMUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN
    USE_THEN "dom" (fun t1 -> USE_THEN "ac" (fun t2 -> USE_THEN "anz"
     (fun t3 -> USE_THEN "wv" (fun t4 ->
        REWRITE_TAC[t1; t2; t3; t4; RING_VECTOR_MATRIX_VECTOR_MUL])))) THEN
    MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `a:A`; `w:A^2`]
      RING_MATRIX_VECTOR_MUL_LMUL) THEN
    ANTS_TAC THENL
     [USE_THEN "ac" (fun t1 -> USE_THEN "wv" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2]));
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "yaw" (SUBST1_TAC o SYM) THEN
    USE_THEN "fixd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the matrices of fg multiply the first column by e *)
  SUBGOAL_THEN
   `!s:H. s IN fg
          ==> ring_matrix_vector_mul r ((rho:H->A^2^2) s) (w:A^2) =
              lambda i. ring_mul r e ((P:A^2^2)$i$1)`
  (LABEL_TAC "cl4") THENL
   [X_GEN_TAC `s:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r ((rho:H->A^2^2) s)` ASSUME_TAC THENL
     [USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_VECTOR_SMUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN
    USE_THEN "dom" (fun t1 -> USE_THEN "ac" (fun t2 -> USE_THEN "anz"
     (fun t3 -> REWRITE_TAC[t1; t2; t3; RING_VECTOR_MATRIX_VECTOR_MUL])))
    THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      USE_THEN "p11" SUBST1_TAC THEN USE_THEN "p21" SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `a:A`; `w:A^2`]
      RING_MATRIX_VECTOR_MUL_LMUL) THEN
    ANTS_TAC THENL
     [USE_THEN "ac" (fun t1 -> USE_THEN "wv" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2]));
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "yaw" (SUBST1_TAC o SYM) THEN
    USE_THEN "feig" (MP_TAC o SPECL [`s:H`; `y0:A^2`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    USE_THEN "p11" SUBST1_TAC THEN USE_THEN "p21" SUBST1_TAC THEN
    USE_THEN "y01" SUBST1_TAC THEN USE_THEN "y02" SUBST1_TAC THEN
    CONJ_TAC THEN MG_LINE_CONG_RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "yaw" (K ALL_TAC) THEN
  REMOVE_THEN "y01" (K ALL_TAC) THEN
  REMOVE_THEN "y02" (K ALL_TAC) THEN
  REMOVE_THEN "p11" (K ALL_TAC) THEN
  REMOVE_THEN "p21" (K ALL_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:A^2` THEN DISCH_TAC THEN
    USE_THEN "can" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "nnv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rk" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "y0n" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cl2" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cl3" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cl4" ACCEPT_TAC; ALL_TAC] THEN
  (* on the quotient by the line the matrices of fg are the scalar ep *)
  MAP_EVERY X_GEN_TAC [`s:H`; `x:A^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r ((rho:H->A^2^2) s)` ASSUME_TAC THENL
   [USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A^2)$1 IN ring_carrier r /\ x$2 IN ring_carrier r /\
    (ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$1 IN ring_carrier r /\
    (ring_matrix_vector_mul r (rho s) x)$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `x:A^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    UNDISCH_TAC `ring_vector r (x:A^2)` THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "can" MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `y0:A^2`; `x:A^2`]
    RING_MATRIX_VECTOR_MUL_DET_2) THEN
  ANTS_TAC THENL
   [USE_THEN "y0v" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  USE_THEN "feig" (MP_TAC o SPECL [`s:H`; `y0:A^2`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "fdet" (MP_TAC o SPEC `s:H`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul r e
     (ring_sub r
       (ring_mul r ((y0:A^2)$1)
         (ring_sub r ((ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$2)
                     (ring_mul r ep ((x:A^2)$2))))
       (ring_mul r (y0$2)
         (ring_sub r ((ring_matrix_vector_mul r (rho s) x)$1)
                     (ring_mul r ep (x$1))))) = ring_0 r`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN MG_LINE_CONG_RING_TAC;
    DISCH_TAC THEN MATCH_MP_TAC MG_LINE_CONG_MUL_EQ_0 THEN
    EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[] THEN
    MG_LINE_CONG_CARRIER_TAC]);;

the_interface := mg_line_exact_saved_interface;;
type_invention_error := mg_line_exact_saved_tie;;
