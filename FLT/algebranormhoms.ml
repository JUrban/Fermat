(* ========================================================================= *)
(* Norm of an element of a free finite algebra as a product of conjugates.   *)
(* Let f : w -> t be a ring homomorphism with a free basis b of size n       *)
(* (free_basis), l a field, e : w -> l a ring homomorphism, and sg i (i in a *)
(* finite set s with CARD s = n) ring homomorphisms t -> l with sg i (f x) = *)
(* e x for x in w, pairwise distinct on the carrier of t. Then e maps the    *)
(* norm algebra_norm(w,t) f a of each a in t to the product over s of the sg *)
(* i a (ALGEBRA_NORM_EQ_PRODUCT_ALGEBRA_HOMS). Proof: index s by the k < n   *)
(* (HAS_SIZE_INDEX, RING_PRODUCT_IMAGE) and write tu k for the k-th          *)
(* homomorphism. The norm is the determinant of the matrix M of              *)
(* multiplication by a in the basis (ALGEBRA_NORM_FREE_BASIS), and e(det M)  *)
(* is the determinant of e o M (RING_DET_HOMOMORPHISM). Applying tu k to the *)
(* basis expansion of a * b j (BASIS_COORDINATES_EXPAND, a local lemma)      *)
(* gives S (e o M) = diag(tu k a) S for the matrix S = (tu k (b j)), so det  *)
(* S * e(det M) = (product of the tu k a) * det S (RING_DET_MUL,             *)
(* RING_DET_ROWS_MUL). Finally det S is nonzero (a local lemma): a linear    *)
(* relation between its rows extends by linearity to all of t                *)
(* (RING_DET_INDEPENDENT_ROWS), and Dedekind's independence of distinct      *)
(* homomorphisms (RING_HOMOMORPHISMS_INDEPENDENT) makes it trivial; cancel   *)
(* det S in the field l.                                                     *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;

let ALGEBRA_NORM_EQ_PRODUCT_ALGEBRA_HOMS =
  let ring_hom_basis_expansion = prove
   (`!w t l (f:A->B) (e:A->C) n b (u:B->C) y.
          ring_homomorphism(w,t) f /\ free_basis(w,t) f n b /\
          ring_homomorphism(t,l) u /\ ring_homomorphism(w,l) e /\
          (!x. x IN ring_carrier w ==> u(f x) = e x) /\
          y IN ring_carrier t
          ==> u y = ring_sum l {i | i < n}
                     (\i. ring_mul l (e(basis_coordinates (w,t) f n b y i))
                                     (u(b i)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    SUBGOAL_THEN
     `(!z. z IN ring_carrier w ==> (f:A->B) z IN ring_carrier t) /\
      (!z. z IN ring_carrier t ==> (u:B->C) z IN ring_carrier l) /\
      (!i. basis_coordinates (w,t) f n b (y:B) i IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BASIS_COORDINATES_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->B`; `w:A ring`; `t:B ring`; `n:num`; `b:num->B`;
                   `y:B`] BASIS_COORDINATES_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL
     [`\i. ring_mul t ((f:A->B)(basis_coordinates (w,t) f n b (y:B) i))
                      ((b:num->B) i)`; `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(t,l) (u:B->C)`))) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:B ring`; `l:C ring`; `u:B->C`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; o_THM])) in
  let ring_det_basis_homs_nonzero = prove
   (`!w t l (f:A->B) (e:A->C) n b (tu:num->B->C).
          ring_homomorphism(w,t) f /\ free_basis(w,t) f n b /\
          field l /\ ring_homomorphism(w,l) e /\
          (!k. k < n ==> ring_homomorphism(t,l) (tu k) /\
                         !x. x IN ring_carrier w ==> tu k (f x) = e x) /\
          (!k k'. k < n /\ k' < n /\ ~(k = k')
                  ==> ?x. x IN ring_carrier t /\ ~(tu k x = tu k' x))
          ==> ~(ring_det l {i | i < n} (\k j. tu k (b j)) = ring_0 l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    SUBGOAL_THEN
     `(!k z. k < n /\ z IN ring_carrier t ==> (tu:num->B->C) k z IN
       ring_carrier l) /\
      (!z. z IN ring_carrier w ==> (e:A->C) z IN ring_carrier l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC RING_DET_INDEPENDENT_ROWS THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `c:num->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tu:num->B->C`; `t:B ring`; `l:C ring`; `{i:num | i < n}`;
                   `c:num->C`] RING_HOMOMORPHISMS_INDEPENDENT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. (e:A->C)(basis_coordinates (w,t) (f:A->B) n b (x:B) j) IN
          ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {j:num | j < n}
       (\j. ring_mul l ((e:A->C)(basis_coordinates (w,t) (f:A->B) n b (x:B) j))
             (ring_sum l {i:num | i < n}
               (\i. ring_mul l ((c:num->C) i) ((tu:num->B->C) i (b j)))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM;
        RING_MUL_RZERO]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {i:num | i < n}
       (\i. ring_sum l {j:num | j < n}
             (\j. ring_mul l ((c:num->C) i)
                   (ring_mul l ((e:A->C)(basis_coordinates (w,t) (f:A->B) n b
                     (x:B) j)) ((tu:num->B->C) i (b j)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`w:A ring`; `t:B ring`; `l:C ring`; `f:A->B`; `e:A->C`;
                     `n:num`; `b:num->B`; `(tu:num->B->C) i`; `x:B`]
                       ring_hom_basis_expansion) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(GSYM RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (GSYM RING_SUM_LMUL) o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_MUL_AC; RING_MUL]) in
  let algebra_norm_product_homs_index = prove
   (`!w t l (f:A->B) (e:A->C) n b (tu:num->B->C) a.
          ring_homomorphism(w,t) f /\ free_basis(w,t) f n b /\
          field l /\ ring_homomorphism(w,l) e /\
          (!k. k < n ==> ring_homomorphism(t,l) (tu k) /\
                         !x. x IN ring_carrier w ==> tu k (f x) = e x) /\
          (!k k'. k < n /\ k' < n /\ ~(k = k')
                  ==> ?x. x IN ring_carrier t /\ ~(tu k x = tu k' x)) /\
          a IN ring_carrier t
          ==> e(algebra_norm(w,t) f a) =
              ring_product l {k | k < n} (\k. tu k a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    SUBGOAL_THEN
     `(!k z. k < n /\ z IN ring_carrier t
             ==> (tu:num->B->C) k z IN ring_carrier l) /\
      (!z. z IN ring_carrier w ==> (e:A->C) z IN ring_carrier l) /\
      (!i j. j < n
             ==> mul_matrix (w,t) (f:A->B) n b (a:B) i j IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[mul_matrix] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BASIS_COORDINATES_IN_CARRIER;
                    RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:A ring`; `t:B ring`; `l:C ring`; `f:A->B`; `e:A->C`;
                   `n:num`; `b:num->B`; `tu:num->B->C`]
                     ring_det_basis_homs_nonzero) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:A->B`; `w:A ring`; `t:B ring`; `n:num`; `b:num->B`;
                   `a:B`] ALGEBRA_NORM_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`w:A ring`; `l:C ring`; `e:A->C`; `{i:num | i < n}`;
                   `mul_matrix (w,t) (f:A->B) n b (a:B)`]
     RING_DET_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN EXISTS_TAC `l:C ring` THEN
    EXISTS_TAC
     `ring_det l {i:num | i < n} (\k j. (tu:num->B->C) k ((b:num->B) j))` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_DET; RING_PRODUCT] THEN
    MP_TAC(ISPECL [`l:C ring`; `{i:num | i < n}`;
                   `\k j. (tu:num->B->C) k ((b:num->B) j)`;
                   `\i j. (e:A->C)(mul_matrix (w,t) (f:A->B) n b (a:B) i j)`]
     RING_DET_MUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MP_TAC(ISPECL [`l:C ring`; `{i:num | i < n}`;
                   `\k. (tu:num->B->C) k (a:B)`;
                   `\k j. (tu:num->B->C) k ((b:num->B) j)`]
     RING_DET_ROWS_MUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL
     [`l:C ring`;
      `ring_det l {i:num | i < n} (\k j. (tu:num->B->C) k ((b:num->B) j))`;
      `ring_product l {i:num | i < n} (\k. (tu:num->B->C) k (a:B))`]
     RING_MUL_SYM) THEN
    REWRITE_TAC[RING_DET; RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(t,l) ((tu:num->B->C) k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(tu:num->B->C) k (ring_mul t (a:B) ((b:num->B) j))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`w:A ring`; `t:B ring`; `l:C ring`; `f:A->B`; `e:A->C`;
                     `n:num`; `b:num->B`; `(tu:num->B->C) k`;
                     `ring_mul t (a:B) ((b:num->B) j)`]
                       ring_hom_basis_expansion) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[mul_matrix] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SMT_TAC[RING_MUL; BASIS_COORDINATES_IN_CARRIER];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]]) in
  prove
   (`!w t l (f:A->B) (e:A->C) n b (s:K->bool) (sg:K->B->C) a.
          ring_homomorphism(w,t) f /\ free_basis(w,t) f n b /\
          field l /\ ring_homomorphism(w,l) e /\ FINITE s /\ CARD s = n /\
          (!i. i IN s
               ==> ring_homomorphism(t,l) (sg i) /\
                   !x. x IN ring_carrier w ==> sg i (f x) = e x) /\
          (!i j. i IN s /\ j IN s /\
                 (!x. x IN ring_carrier t ==> sg i x = sg j x)
                 ==> i = j) /\
          a IN ring_carrier t
          ==> e(algebra_norm(w,t) f a) = ring_product l s (\i. sg i a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:K->bool`; `n:num`] HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `s = IMAGE (p:num->K) {k | k < n}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
    MP_TAC(ISPECL [`w:A ring`; `t:B ring`; `l:C ring`; `f:A->B`; `e:A->C`;
                   `n:num`; `b:num->B`; `\k. (sg:K->B->C)((p:num->K) k)`;
                   `a:B`] algebra_norm_product_homs_index) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `k':num`] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`] THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN UNDISCH_TAC `~(k:num =
      k')` THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[]);;
