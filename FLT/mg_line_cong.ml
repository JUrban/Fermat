(* ========================================================================= *)
(* A LINE IN THE PLANE OVER A DISCRETE VALUATION RING FROM CONGRUENCES.      *)
(*                                                                           *)
(* Let r be a discrete valuation ring and nn a set of vectors of r^2. For    *)
(* vectors y, z write D(y,z) = y1 z2 - y2 z1. The file proves, by            *)
(* polynomial identities and divisibility alone:                             *)
(*  - RING_MATRIX_VECTOR_MUL_DET_2: D(m y, m z) = det(m) D(y,z).             *)
(*  - RING_DET_2_EIGEN_CONGRUENCE: if d divides det(m) - e and the           *)
(*    components of tc (m y - e y) and of tc (m z - e z), then d divides     *)
(*    (e - e e) tc tc D(y,z): two vectors that a matrix multiplies by e      *)
(*    modulo d, where the determinant is e modulo d and e - e e is a unit,   *)
(*    are dependent modulo d.                                                *)
(*  - RING_DET_2_FROBENIUS_CONGRUENCE: if d divides det(m) - e and the       *)
(*    components of tc (ep m y - e y), then d divides                        *)
(*    e tc (ep D(y,x) - D(y, m x)) for every x: on the quotient by the line  *)
(*    of y the matrix m is the scalar ep modulo d.                           *)
(*  - DVR_VECTOR_2_PRIMITIVE: a vector other than 0 is a multiple a w, a     *)
(*    not 0, of a vector w with a coordinate outside the maximal ideal.      *)
(*  - RING_MATRIX_DET_FIXES_ALL_2: a matrix that fixes every vector has      *)
(*    determinant 1. RING_VECTOR_DISPLACEMENTS_CONJUGATE_STABLE: if the      *)
(*    matrices rho d, d in dg, normalize those of ig, they map the vectors   *)
(*    rho s x - x, s in ig, to such vectors.                                 *)
(*  - ADICALLY_COMPLETE_DIVIDES_POW_EQ_0: in a ring that is complete for an  *)
(*    ideal j only 0 is divisible by all the powers of an element of j.      *)
(*  - RING_VECTOR_LINE_OF_EIGEN_CONGRUENCES_2: let dv n be elements such     *)
(*    that only 0 is divisible by all of them, and ta, tb not 0. Suppose     *)
(*    that nn holds a vector other than 0; that for every n some matrix m    *)
(*    and some e with e - e e a unit have det(m) = e modulo dv n and         *)
(*    ta (m y - e y) = 0 modulo dv n for all y in nn; that the matrices      *)
(*    rho g, g in dg, map nn into itself; and that for g in fg the           *)
(*    determinant of rho g is a unit and for every n some e has det(rho g)   *)
(*    = e and tb (ep rho g y - e y) = 0 modulo dv n on nn. Then there is a   *)
(*    matrix P with invertible determinant such                              *)
(*    that nn lies in the line of the first column of P, the matrices rho g, *)
(*    g in dg, map that line into itself, and rho g - ep maps the plane into *)
(*    it for g in fg.                                                        *)
(* In the application r is a complete discrete valuation ring of residue     *)
(* characteristic p, dv n = p^n, nn the vectors s x - x for s in an inertia  *)
(* group, m the matrix of an inertia element that squares the p^n-th roots   *)
(* of unity (e = 2), dg a decomposition group and fg its Frobenius elements. *)
(*                                                                           *)
(* The file needs FLT/flatordline.ml (for RING_VECTOR_UNIMODULAR_            *)
(* COLUMN_2; it brings FLT/galrepcond.ml with IN_RING_VECTOR_LINE_           *)
(* COLUMN_2 and Library/matrix_groups.ml) and ANT/dedekind_struct.ml         *)
(* (DVR_DIVIDES_TOTAL). Its text is read with num on top, then real, then    *)
(* int; the interface and type_invention_error are restored at the end.      *)
(* ========================================================================= *)

let mg_line_cong_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/flatordline.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := true;;

let mg_line_cong_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* Divisibility of a sum, a difference or a product from the divisibility    *)
(* facts among the assumptions.                                              *)

let rec MG_LINE_CONG_DIV_TAC : tactic = fun gl ->
  let carr_tac =
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_0; RING_1] THEN
    NO_TAC in
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THEN MG_LINE_CONG_DIV_TAC)
   ORELSE
   (MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THEN MG_LINE_CONG_DIV_TAC)
   ORELSE
   (MATCH_MP_TAC RING_DIVIDES_RMUL THEN CONJ_TAC THENL
     [MG_LINE_CONG_DIV_TAC; carr_tac]) ORELSE
   (MATCH_MP_TAC RING_DIVIDES_LMUL THEN CONJ_TAC THENL
     [carr_tac; MG_LINE_CONG_DIV_TAC])) gl;;

(* Membership of a compound element in the carrier of the ring, from the     *)
(* memberships among the assumptions.                                        *)

let rec MG_LINE_CONG_CARRIER_TAC : tactic = fun gl ->
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC RING_MATRIX_DET ORELSE
   MATCH_ACCEPT_TAC RING_0 ORELSE MATCH_ACCEPT_TAC RING_1 ORELSE
   (MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN MG_LINE_CONG_CARRIER_TAC)
   ORELSE
   (MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN MG_LINE_CONG_CARRIER_TAC)
   ORELSE
   (MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MG_LINE_CONG_CARRIER_TAC)
   ORELSE
   (MATCH_MP_TAC RING_NEG THEN MG_LINE_CONG_CARRIER_TAC)) gl;;

(* In an integral domain a factor other than 0 can be cancelled from a       *)
(* product that is 0.                                                        *)

let MG_LINE_CONG_MUL_EQ_0 = prove
 (`!(r:A ring) a b.
        integral_domain r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
        b IN ring_carrier r /\ ring_mul r a b = ring_0 r
        ==> b = ring_0 r`,
  MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The determinant form of two vectors under a matrix.                       *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_DET_2 = prove
 (`!(r:A ring) (m:A^2^2) (y:A^2) (z:A^2).
        ring_matrix r m /\ ring_vector r y /\ ring_vector r z
        ==> ring_sub r
              (ring_mul r ((ring_matrix_vector_mul r m y)$1)
                          ((ring_matrix_vector_mul r m z)$2))
              (ring_mul r ((ring_matrix_vector_mul r m y)$2)
                          ((ring_matrix_vector_mul r m z)$1)) =
            ring_mul r (ring_matrix_det r m)
              (ring_sub r (ring_mul r (y$1) (z$2)) (ring_mul r (y$2) (z$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2] THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r /\
    (y:A^2)$1 IN ring_carrier r /\ y$2 IN ring_carrier r /\
    (z:A^2)$1 IN ring_carrier r /\ z$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_vector r (z:A^2)` THEN
    UNDISCH_TAC `ring_vector r (y:A^2)` THEN
    UNDISCH_TAC `ring_matrix r (m:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A unit factor can be dropped from a multiple.                             *)
(* ------------------------------------------------------------------------- *)

let RING_DIVIDES_UNIT_LMUL_CANCEL = prove
 (`!(r:A ring) d u x.
        ring_unit r u /\ x IN ring_carrier r /\
        ring_divides r d (ring_mul r u x)
        ==> ring_divides r d x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x:A = ring_mul r w (ring_mul r u x)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `u:A`; `w:A`; `x:A`] (RING_RULE
     `!(r:A ring) u w x.
          u IN ring_carrier r /\ w IN ring_carrier r /\
          x IN ring_carrier r /\ ring_mul r u w = ring_1 r
          ==> x = ring_mul r w (ring_mul r u x)`)) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two vectors that a matrix multiplies by e modulo d. The matrix enters     *)
(* through the images yy, zz of the vectors y, z and its determinant dt.     *)
(* ------------------------------------------------------------------------- *)

let MG_LINE_CONG_ID1 = RING_RULE
 `!(r:A ring) tc e dt y1 y2 z1 z2 yy1 yy2 zz1 zz2.
        tc IN ring_carrier r /\ e IN ring_carrier r /\
        dt IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        yy1 IN ring_carrier r /\ yy2 IN ring_carrier r /\
        zz1 IN ring_carrier r /\ zz2 IN ring_carrier r /\
        ring_sub r (ring_mul r yy1 zz2) (ring_mul r yy2 zz1) =
        ring_mul r dt (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1))
        ==> ring_mul r (ring_sub r e (ring_mul r e e))
              (ring_mul r (ring_mul r tc tc)
                (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1))) =
            ring_sub r
             (ring_add r
               (ring_sub r
                 (ring_mul r
                   (ring_mul r tc (ring_sub r yy1 (ring_mul r e y1)))
                   (ring_mul r tc (ring_sub r zz2 (ring_mul r e z2))))
                 (ring_mul r
                   (ring_mul r tc (ring_sub r yy2 (ring_mul r e y2)))
                   (ring_mul r tc (ring_sub r zz1 (ring_mul r e z1)))))
               (ring_mul r (ring_mul r tc e)
                 (ring_add r
                   (ring_sub r
                     (ring_mul r
                       (ring_mul r tc (ring_sub r yy1 (ring_mul r e y1))) z2)
                     (ring_mul r
                       (ring_mul r tc (ring_sub r yy2 (ring_mul r e y2))) z1))
                   (ring_sub r
                     (ring_mul r y1
                       (ring_mul r tc (ring_sub r zz2 (ring_mul r e z2))))
                     (ring_mul r y2
                       (ring_mul r tc (ring_sub r zz1 (ring_mul r e z1))))))))
             (ring_mul r (ring_mul r tc tc)
               (ring_mul r (ring_sub r dt e)
                 (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1))))`;;

let RING_DET_2_EIGEN_CONGRUENCE = prove
 (`!(r:A ring) d tc e dt y1 y2 z1 z2 yy1 yy2 zz1 zz2.
        tc IN ring_carrier r /\ e IN ring_carrier r /\
        dt IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        yy1 IN ring_carrier r /\ yy2 IN ring_carrier r /\
        zz1 IN ring_carrier r /\ zz2 IN ring_carrier r /\
        ring_sub r (ring_mul r yy1 zz2) (ring_mul r yy2 zz1) =
        ring_mul r dt (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1)) /\
        ring_divides r d (ring_sub r dt e) /\
        ring_divides r d (ring_mul r tc (ring_sub r yy1 (ring_mul r e y1))) /\
        ring_divides r d (ring_mul r tc (ring_sub r yy2 (ring_mul r e y2))) /\
        ring_divides r d (ring_mul r tc (ring_sub r zz1 (ring_mul r e z1))) /\
        ring_divides r d (ring_mul r tc (ring_sub r zz2 (ring_mul r e z2)))
        ==> ring_divides r d
             (ring_mul r (ring_sub r e (ring_mul r e e))
               (ring_mul r (ring_mul r tc tc)
                 (ring_sub r (ring_mul r y1 z2) (ring_mul r y2 z1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tc:A`; `e:A`; `dt:A`; `y1:A`; `y2:A`; `z1:A`; `z2:A`;
    `yy1:A`; `yy2:A`; `zz1:A`; `zz2:A`] MG_LINE_CONG_ID1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MG_LINE_CONG_DIV_TAC);;

(* ------------------------------------------------------------------------- *)
(* A vector that ep times a matrix multiplies by e modulo d: modulo d, and   *)
(* up to the factor e tc, the matrix is the scalar ep on the quotient by the *)
(* line of the vector.                                                       *)
(* ------------------------------------------------------------------------- *)

let MG_LINE_CONG_ID2 = RING_RULE
 `!(r:A ring) tc e ep dt y1 y2 x1 x2 yy1 yy2 xx1 xx2.
        tc IN ring_carrier r /\ e IN ring_carrier r /\
        ep IN ring_carrier r /\ dt IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        yy1 IN ring_carrier r /\ yy2 IN ring_carrier r /\
        xx1 IN ring_carrier r /\ xx2 IN ring_carrier r /\
        ring_sub r (ring_mul r yy1 xx2) (ring_mul r yy2 xx1) =
        ring_mul r dt (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1))
        ==> ring_mul r e
              (ring_mul r tc
                (ring_sub r
                  (ring_mul r ep
                    (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1)))
                  (ring_sub r (ring_mul r y1 xx2) (ring_mul r y2 xx1)))) =
            ring_sub r
             (ring_sub r
               (ring_mul r
                 (ring_mul r tc
                   (ring_sub r (ring_mul r ep yy1) (ring_mul r e y1))) xx2)
               (ring_mul r
                 (ring_mul r tc
                   (ring_sub r (ring_mul r ep yy2) (ring_mul r e y2))) xx1))
             (ring_mul r (ring_mul r ep tc)
               (ring_mul r (ring_sub r dt e)
                 (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1))))`;;

let RING_DET_2_FROBENIUS_CONGRUENCE = prove
 (`!(r:A ring) d tc e ep dt y1 y2 x1 x2 yy1 yy2 xx1 xx2.
        tc IN ring_carrier r /\ e IN ring_carrier r /\
        ep IN ring_carrier r /\ dt IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        yy1 IN ring_carrier r /\ yy2 IN ring_carrier r /\
        xx1 IN ring_carrier r /\ xx2 IN ring_carrier r /\
        ring_sub r (ring_mul r yy1 xx2) (ring_mul r yy2 xx1) =
        ring_mul r dt (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1)) /\
        ring_divides r d (ring_sub r dt e) /\
        ring_divides r d
         (ring_mul r tc (ring_sub r (ring_mul r ep yy1) (ring_mul r e y1))) /\
        ring_divides r d
         (ring_mul r tc (ring_sub r (ring_mul r ep yy2) (ring_mul r e y2)))
        ==> ring_divides r d
             (ring_mul r e
               (ring_mul r tc
                 (ring_sub r
                   (ring_mul r ep
                     (ring_sub r (ring_mul r y1 x2) (ring_mul r y2 x1)))
                   (ring_sub r (ring_mul r y1 xx2) (ring_mul r y2 xx1)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tc:A`; `e:A`; `ep:A`; `dt:A`; `y1:A`; `y2:A`; `x1:A`;
    `x2:A`; `yy1:A`; `yy2:A`; `xx1:A`; `xx2:A`] MG_LINE_CONG_ID2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MG_LINE_CONG_DIV_TAC);;

(* ------------------------------------------------------------------------- *)
(* Over a discrete valuation ring a vector other than 0 is a multiple, by an *)
(* element other than 0, of a vector with a coordinate outside the maximal   *)
(* ideal.                                                                    *)
(* ------------------------------------------------------------------------- *)

let DVR_VECTOR_2_PRIMITIVE = prove
 (`!(r:A ring) j (y:A^2).
        DVR r /\ maximal_ideal r j /\ ring_vector r y /\
        ~(y = lambda i. ring_0 r)
        ==> ?a (w:A^2).
              a IN ring_carrier r /\ ~(a = ring_0 r) /\ ring_vector r w /\
              ~(w$1 IN j /\ w$2 IN j) /\
              y = lambda i. ring_mul r a (w$i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_vector; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN `~((ring_1 r:A) IN j)` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal r (j:A->bool)` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(y:A^2)$1`; `(y:A^2)$2`] DVR_DIVIDES_TOTAL) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THENL
   [MAP_EVERY EXISTS_TAC
     [`(y:A^2)$1`; `(lambda i. if i = 1 then ring_1 r else c):A^2`] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((y:A^2)$1 = ring_0 r /\ y$2 = ring_0 r)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    MAP_EVERY EXISTS_TAC
     [`(y:A^2)$2`; `(lambda i. if i = 1 then c else ring_1 r):A^2`] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((y:A^2)$1 = ring_0 r /\ y$2 = ring_0 r)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

(* The conjuncts of a theorem as assumptions with the given labels.          *)

let mg_line_cong_labels (labs:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c) (zip labs (CONJUNCTS th));;

(* The assumptions with the given labels, handed to a tactic as a list.      *)

let mg_line_cong_uses (labs:string list) (ttac:thm list -> tactic) : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) labs) (asl,w);;

(* RING_TAC for an identity: the equations among the assumptions are         *)
(* dropped first.                                                            *)

let MG_LINE_CONG_RING_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* In a ring that is complete for an ideal j only 0 is divisible by all the  *)
(* powers of an element of j.                                                *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_DIVIDES_POW_EQ_0 = prove
 (`!(r:A ring) j t a.
        ring_ideal r j /\ adically_complete r j /\ t IN j /\
        a IN ring_carrier r /\
        (!n. ring_divides r (ring_pow r t n) a)
        ==> a = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels ["jid"; "cpl"; "tj"; "ac"; "dvs"]) THEN
  USE_THEN "jid" (fun ji -> USE_THEN "cpl" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MATCH_MP ADICALLY_COMPLETE ji])) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "ac" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "dvs" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
  USE_THEN "jid" (fun t1 -> USE_THEN "tj" (fun t2 -> REWRITE_TAC[t1; t2])));;

(* ------------------------------------------------------------------------- *)
(* A matrix that fixes every vector has determinant 1.                       *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_FIXES_ALL_2 = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m /\
        (!x. ring_vector r x ==> ring_matrix_vector_mul r m x = x)
        ==> ring_matrix_det r m = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`;
                 `(lambda i. if i = 1 then ring_1 r else ring_0 r):A^2`;
                 `(lambda i. if i = 1 then ring_0 r else ring_1 r):A^2`]
    RING_MATRIX_VECTOR_MUL_DET_2) THEN
  SUBGOAL_THEN
   `ring_vector r ((lambda i. if i = 1 then ring_1 r else ring_0 r):A^2) /\
    ring_vector r ((lambda i. if i = 1 then ring_0 r else ring_1 r):A^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
           RING_0; RING_1; RING_SUB_RZERO; RING_MATRIX_DET] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The displacements s x - x for s in a set ig are mapped to displacements   *)
(* by the matrices of a set dg that normalizes ig through rho.               *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_DISPLACEMENTS_CONJUGATE_STABLE = prove
 (`!(r:A ring) (rho:H->A^N^N) (ig:H->bool) (dg:H->bool).
        (!s. s IN ig \/ s IN dg ==> ring_matrix r (rho s)) /\
        (!d s. d IN dg /\ s IN ig
               ==> ?s'. s' IN ig /\
                        ring_matrix_mul r (rho d) (rho s) =
                        ring_matrix_mul r (rho s') (rho d))
        ==> !d y. d IN dg /\
                  y IN {(lambda i. ring_sub r
                          ((ring_matrix_vector_mul r (rho s) x)$i)
                          (x$i)):A^N |
                        s,x | s IN ig /\ ring_vector r x}
                  ==> ring_matrix_vector_mul r (rho d) y IN
                      {(lambda i. ring_sub r
                          ((ring_matrix_vector_mul r (rho s) x)$i)
                          (x$i)):A^N |
                       s,x | s IN ig /\ ring_vector r x}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mat") (LABEL_TAC "cj")) THEN
  MAP_EVERY X_GEN_TAC [`d:H`; `y:A^N`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s:H` (X_CHOOSE_THEN `x:A^N`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
  REMOVE_THEN "cj" (MP_TAC o SPECL [`d:H`; `s:H`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':H` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix r ((rho:H->A^N^N) d) /\ ring_matrix r (rho s) /\
    ring_matrix r (rho s')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "mat" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`s':H`; `ring_matrix_vector_mul r ((rho:H->A^N^N) d) (x:A^N)`] THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE. The elements dv n separate 0; nn is a set of vectors with a     *)
(* member other than 0; modulo every dv n some matrix with determinant e, e  *)
(* - e e a unit, multiplies the members of nn (times ta) by e; the matrices  *)
(* rho s, s in dg, map nn to itself; for s in fg the determinant of rho s is *)
(* a unit, and modulo every dv n it is an element e such that ep times rho s *)
(* multiplies the members of nn (times tb) by e.                             *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_OF_EIGEN_CONGRUENCES_2 = prove
 (`!(r:A ring) j (dv:num->A) ta tb ep (nn:A^2->bool) (rho:H->A^2^2)
    (dg:H->bool) (fg:H->bool).
        DVR r /\ maximal_ideal r j /\
        (!a. a IN ring_carrier r /\ (!n. ring_divides r (dv n) a)
             ==> a = ring_0 r) /\
        ta IN ring_carrier r /\ ~(ta = ring_0 r) /\
        tb IN ring_carrier r /\ ~(tb = ring_0 r) /\
        ep IN ring_carrier r /\
        (!y. y IN nn ==> ring_vector r y) /\
        (?y. y IN nn /\ ~(y = lambda i. ring_0 r)) /\
        (!s. s IN dg \/ s IN fg ==> ring_matrix r (rho s)) /\
        (!s y. s IN dg /\ y IN nn
               ==> ring_matrix_vector_mul r (rho s) y IN nn) /\
        (!n. ?(m:A^2^2) e.
               ring_matrix r m /\ e IN ring_carrier r /\
               ring_unit r (ring_sub r e (ring_mul r e e)) /\
               ring_divides r (dv n) (ring_sub r (ring_matrix_det r m) e) /\
               !y i. y IN nn /\ 1 <= i /\ i <= 2
                     ==> ring_divides r (dv n)
                          (ring_mul r ta
                            (ring_sub r ((ring_matrix_vector_mul r m y)$i)
                                        (ring_mul r e (y$i))))) /\
        (!s. s IN fg ==> ring_unit r (ring_matrix_det r (rho s))) /\
        (!s n. s IN fg
               ==> ?e. e IN ring_carrier r /\
                       ring_divides r (dv n)
                        (ring_sub r (ring_matrix_det r (rho s)) e) /\
                       !y i. y IN nn /\ 1 <= i /\ i <= 2
                             ==> ring_divides r (dv n)
                                  (ring_mul r tb
                                    (ring_sub r
                                      (ring_mul r ep
                                        ((ring_matrix_vector_mul r (rho s) y)$
                                         i))
                                      (ring_mul r e (y$i)))))
        ==> ?P:A^2^2.
              ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
              (!y. y IN nn ==> y IN ring_vector_line r (lambda i. P$i$1)) /\
              (!s. s IN dg
                   ==> ring_matrix_vector_mul r (rho s) (lambda i. P$i$1) IN
                       ring_vector_line r (lambda i. P$i$1)) /\
              (!s x. s IN fg /\ ring_vector r x
                     ==> ((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rho s) x)$i)
                             (ring_mul r ep (x$i))):A^2) IN
                         ring_vector_line r (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["dvr"; "max"; "sep"; "tac"; "tanz"; "tbc"; "tbnz"; "epc"; "nnv"; "nne";
    "mat"; "stab"; "cga"; "gl"; "cgb"]) THEN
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
    SUBGOAL_THEN
     `ring_mul r (ring_mul r ta ta)
        (ring_sub r (ring_mul r ((y:A^2)$1) ((z:A^2)$2))
                    (ring_mul r (y$2) (z$1))) = ring_0 r`
    MP_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB]] THEN
    USE_THEN "sep" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "cga" (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A^2^2` (X_CHOOSE_THEN `e:A`
     (mg_line_cong_labels ["mm"; "ec"; "eu"; "de"; "cg"]))) THEN
    MATCH_MP_TAC RING_DIVIDES_UNIT_LMUL_CANCEL THEN
    EXISTS_TAC `ring_sub r e (ring_mul r e e):A` THEN
    USE_THEN "eu" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
    MATCH_MP_TAC RING_DET_2_EIGEN_CONGRUENCE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_det r (m:A^2^2)`;
      `(ring_matrix_vector_mul r (m:A^2^2) (y:A^2))$1`;
      `(ring_matrix_vector_mul r (m:A^2^2) (y:A^2))$2`;
      `(ring_matrix_vector_mul r (m:A^2^2) (z:A^2))$1`;
      `(ring_matrix_vector_mul r (m:A^2^2) (z:A^2))$2`] THEN
    SUBGOAL_THEN
     `(ring_matrix_vector_mul r (m:A^2^2) (y:A^2))$1 IN ring_carrier r /\
      (ring_matrix_vector_mul r m y)$2 IN ring_carrier r /\
      (ring_matrix_vector_mul r m (z:A^2))$1 IN ring_carrier r /\
      (ring_matrix_vector_mul r m z)$2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `y:A^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `z:A^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `y:A^2`; `z:A^2`]
      RING_MATRIX_VECTOR_MUL_DET_2) THEN
    ANTS_TAC THENL
     [USE_THEN "mm" (fun th -> ASM_REWRITE_TAC[th]); DISCH_TAC] THEN
    REMOVE_THEN "cg" (fun th ->
      MP_TAC(SPECL [`y:A^2`; `1`] th) THEN MP_TAC(SPECL [`y:A^2`; `2`] th) THEN
      MP_TAC(SPECL [`z:A^2`; `1`] th) THEN
      MP_TAC(SPECL [`z:A^2`; `2`] th)) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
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
  REMOVE_THEN "yaw" (K ALL_TAC) THEN
  REMOVE_THEN "y01" (K ALL_TAC) THEN
  REMOVE_THEN "y02" (K ALL_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:A^2` THEN DISCH_TAC THEN
    USE_THEN "can" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "nnv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rk" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "y0n" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cl2" ACCEPT_TAC; ALL_TAC] THEN
  (* on the quotient by the line the matrices of fg are the scalar ep *)
  MAP_EVERY X_GEN_TAC [`s:H`; `x:A^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r ((rho:H->A^2^2) s)` ASSUME_TAC THENL
   [USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A^2)$1 IN ring_carrier r /\ x$2 IN ring_carrier r /\
    (ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$1 IN ring_carrier r /\
    (ring_matrix_vector_mul r (rho s) x)$2 IN ring_carrier r /\
    (ring_matrix_vector_mul r (rho s) (y0:A^2))$1 IN ring_carrier r /\
    (ring_matrix_vector_mul r (rho s) y0)$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `x:A^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `y0:A^2`]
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
  SUBGOAL_THEN
   `ring_sub r
     (ring_mul r ep
       (ring_sub r (ring_mul r ((y0:A^2)$1) ((x:A^2)$2))
                   (ring_mul r (y0$2) (x$1))))
     (ring_sub r
       (ring_mul r (y0$1)
         ((ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$2))
       (ring_mul r (y0$2) ((ring_matrix_vector_mul r (rho s) x)$1))) =
    ring_0 r`
  MP_TAC THENL
   [MATCH_MP_TAC MG_LINE_CONG_MUL_EQ_0 THEN EXISTS_TAC `tb:A` THEN
    USE_THEN "dom" (fun t1 -> USE_THEN "tbc" (fun t2 -> USE_THEN "tbnz"
     (fun t3 -> REWRITE_TAC[t1; t2; t3]))) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MG_LINE_CONG_CARRIER_TAC; DISCH_TAC] THEN
    USE_THEN "sep" MATCH_MP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MG_LINE_CONG_CARRIER_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `xq = ring_mul r tb
       (ring_sub r
         (ring_mul r ep
           (ring_sub r (ring_mul r ((y0:A^2)$1) ((x:A^2)$2))
                       (ring_mul r (y0$2) (x$1))))
         (ring_sub r
           (ring_mul r (y0$1)
             ((ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$2))
           (ring_mul r (y0$2) ((ring_matrix_vector_mul r (rho s) x)$1))))` THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    USE_THEN "cgb" (MP_TAC o SPECL [`s:H`; `n:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A`
     (mg_line_cong_labels ["ec"; "de"; "cg"])) THEN
    ASSUME_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`] RING_MATRIX_DET) THEN
    MATCH_MP_TAC RING_DIVIDES_UNIT_LMUL_CANCEL THEN
    EXISTS_TAC `ring_matrix_det r ((rho:H->A^2^2) s)` THEN
    CONJ_TAC THENL
     [USE_THEN "gl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_matrix_det r ((rho:H->A^2^2) s)) xq =
      ring_add r (ring_mul r e xq)
                 (ring_mul r (ring_sub r (ring_matrix_det r (rho s)) e) xq)`
    SUBST1_TAC THENL [MG_LINE_CONG_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN
      USE_THEN "de" (fun th -> ASM_REWRITE_TAC[th])] THEN
    EXPAND_TAC "xq" THEN
    MATCH_MP_TAC RING_DET_2_FROBENIUS_CONGRUENCE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_det r ((rho:H->A^2^2) s)`;
      `(ring_matrix_vector_mul r ((rho:H->A^2^2) s) (y0:A^2))$1`;
      `(ring_matrix_vector_mul r ((rho:H->A^2^2) s) (y0:A^2))$2`] THEN
    MP_TAC(ISPECL [`r:A ring`; `(rho:H->A^2^2) s`; `y0:A^2`; `x:A^2`]
      RING_MATRIX_VECTOR_MUL_DET_2) THEN
    ANTS_TAC THENL
     [USE_THEN "y0v" (fun th -> ASM_REWRITE_TAC[th]); DISCH_TAC] THEN
    USE_THEN "cg" (fun th ->
      MP_TAC(SPECL [`y0:A^2`; `1`] th) THEN
      MP_TAC(SPECL [`y0:A^2`; `2`] th)) THEN
    USE_THEN "y0n" (fun th -> REWRITE_TAC[th; ARITH]) THEN
    DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_mul r ((y0:A^2)$1)
       (ring_sub r ((ring_matrix_vector_mul r ((rho:H->A^2^2) s) x)$2)
                   (ring_mul r ep ((x:A^2)$2))))
     (ring_mul r (y0$2)
       (ring_sub r ((ring_matrix_vector_mul r (rho s) x)$1)
                   (ring_mul r ep (x$1)))) =
    ring_neg r
     (ring_sub r
       (ring_mul r ep
         (ring_sub r (ring_mul r (y0$1) (x$2)) (ring_mul r (y0$2) (x$1))))
       (ring_sub r
         (ring_mul r (y0$1) ((ring_matrix_vector_mul r (rho s) x)$2))
         (ring_mul r (y0$2) ((ring_matrix_vector_mul r (rho s) x)$1))))`
  SUBST1_TAC THENL [MG_LINE_CONG_RING_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_NEG_0]);;

the_interface := mg_line_cong_saved_interface;;
type_invention_error := mg_line_cong_saved_tie;;
