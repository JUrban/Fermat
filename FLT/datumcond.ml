(* ========================================================================= *)
(* Local conditions VI: a Hecke-Galois datum over T_m whose residual is      *)
(* exactly rbar, with its local conditions (without the last clause, which   *)
(* FLT/datumfrob.ml adds). Its determinant is cyclotomic at lam, and it      *)
(* is unramified at q not dividing M with q <> lam, unipotent on inertia at  *)
(* q || M with q <> lam, ordinary at lam if lam divides M and flat at lam if *)
(* not. ES0, ES2, ES3, ES4 and the U_p dichotomy are hypotheses at the       *)
(* points, in the form of ES0 (ES2 and the dichotomy on two algebras: Ulam   *)
(* in HA', with inc : HA -> HA'). The file needs FLT/datumord.ml and         *)
(* FLT/datumodd.ml.                                                          *)
(*                                                                           *)
(*   RESIDUE_MAP_QUOTIENT_SECTION,                                           *)
(*   GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE and              *)
(*   GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT: residuals equal to rbar,   *)
(*   in quotient form.                                                       *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS: the datum with   *)
(*   its local conditions.                                                   *)
(* ========================================================================= *)

needs "FLT/datumord.ml";;
needs "FLT/datumodd.ml";;

(* ------------------------------------------------------------------------- *)
(* Residuals equal to rbar. RESIDUE_MAP_QUOTIENT_SECTION: a residue map p :  *)
(* T -> k has a ring homomorphism g : k -> T/ker p with g(p x) the coset of  *)
(* x (the inverse of the isomorphism induced by p).                          *)
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE and                *)
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT: if p(rT) = rbar on the       *)
(* Galois group, the residual of rT modulo ker p is the base change of rbar  *)
(* along g, so it is absolutely irreducible, or ordinary at p, when rbar is. *)
(* They take the residual of the datum, exactly rbar, to the quotient form   *)
(* of the hypotheses of FLT/datumlocal.ml, FLT/datumflat.ml and              *)
(* FLT/datumord.ml.                                                          *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUOTIENT_SECTION = prove
 (`!(r:A ring) (k:K ring) (p:A->K).
        residue_map (r,k) p
        ==> ?g. ring_homomorphism(k,quotient_ring r (ring_kernel (r,k) p)) g /\
                !x. x IN ring_carrier r
                    ==> g(p x) = ring_coset r (ring_kernel (r,k) p) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_epimorphism(r:A ring,k:K ring) p` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,k:K ring) p` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (ring_kernel (r:A ring,k:K ring) p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `ring_kernel (r:A ring,k:K ring) p`;
                 `p:A->K`] QUOTIENT_RING_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_kernel (r:A ring,k:K ring) p`;
                   `x:A`; `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(p:A->K) x IN ring_carrier k /\ p y IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `(p:A->K) x`; `(p:A->K) y`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
    DISCH_THEN(X_CHOOSE_THEN `f:(A->bool)->K` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_isomorphism(quotient_ring r (ring_kernel (r:A ring,k:K ring) p),k)
      (f:(A->bool)->K)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ring_epimorphism(r:A ring,k:K ring) p` THEN
      REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        fst(strip_comb(lhs(concl th))) =
        `IMAGE:(A->K)->(A->bool)->K->bool`)) THEN
      REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->K) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      ASM_SIMP_TAC[o_THM];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN
      DISCH_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ] THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:K->A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(p:A->K) x = f(ring_coset r (ring_kernel (r:A ring,k:K ring) p) x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

let GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) (kf:K ring) (pT:E->K)
    (rT:(B->B)->E^N^N) (rbar:(B->B)->K^N^N).
        residue_map (Tr,kf) pT /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        group_homomorphism(galois_group(k,l) h,general_linear_group kf) rbar /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_map pT (rT g) = rbar g) /\
        galois_rep_absolutely_irreducible (k,l) h kf rbar
        ==> galois_rep_absolutely_irreducible (k,l) h
              (quotient_ring Tr (ring_kernel (Tr,kf) pT))
              (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                     (rT g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:K->E->bool` STRIP_ASSUME_TAC o
    MATCH_MP RESIDUE_MAP_QUOTIENT_SECTION) THEN
  SUBGOAL_THEN `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT) /\
                field(quotient_ring Tr (ring_kernel (Tr,kf) pT)) /\
                field(kf:K ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL;
                  FIELD_QUOTIENT_RING; RESIDUE_MAP_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
    `\g. ring_matrix_map (s:K->E->bool) ((rbar:(B->B)->K^N^N) g)`]
    GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_CHARPOLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
      [`galois_group(k,l) (h:A->B)`; `kf:K ring`;
       `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
       `s:K->E->bool`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
      [`galois_group(k,l) (h:A->B)`; `Tr:E ring`;
       `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
       `ring_coset Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `kf:K ring`;
      `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
      `s:K->E->bool`] GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `rbar:(B->B)->K^N^N`)) (concl th) &&
        can (find_term ((=) `pT:E->K`)) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "galois_rep_absolutely_irreducible"))
          (concl th)))) THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_SIMP_TAC[]]);;

let GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) (kf:K ring) (pT:E->K)
    (rT:(B->B)->E^2^2) (rbar:(B->B)->K^2^2) p.
        residue_map (Tr,kf) pT /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        group_homomorphism(galois_group(k,l) h,general_linear_group kf) rbar /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_map pT (rT g) = rbar g) /\
        galois_rep_ordinary_at (k,l) h kf rbar p
        ==> galois_rep_ordinary_at (k,l) h
              (quotient_ring Tr (ring_kernel (Tr,kf) pT))
              (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                     (rT g)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:K->E->bool` STRIP_ASSUME_TAC o
    MATCH_MP RESIDUE_MAP_QUOTIENT_SECTION) THEN
  SUBGOAL_THEN `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
    `\g. ring_matrix_map (s:K->E->bool) ((rbar:(B->B)->K^2^2) g)`]
    GALOIS_REP_ORDINARY_AT_EQUIV) THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,l) (h:A->B),
      general_linear_group
       (quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)))
      (\g. ring_matrix_map (s:K->E->bool) ((rbar:(B->B)->K^2^2) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
      [`galois_group(k,l) (h:A->B)`; `kf:K ring`;
       `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
       `s:K->E->bool`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `rbar:(B->B)->K^2^2`)) (concl th) &&
        can (find_term ((=) `pT:E->K`)) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "galois_rep_ordinary_at")) (concl th)))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `kf:K ring`;
      `quotient_ring Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`;
      `s:K->E->bool`] GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The datum with its local conditions                                       *)
(* (HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS). For an           *)
(* absolutely irreducible rbar that                                          *)
(* is odd (an involution c with det(rbar c) = -1, and char kf = lam <> 2),   *)
(* there is a datum over T_m whose residual is exactly rbar. Its determinant *)
(* is cyclotomic at lam, and it is unramified at every prime q not dividing  *)
(* M with q <> lam, unipotent on inertia at every q || M with q <> lam,      *)
(* ordinary at lam when lam || M (rbar ordinary at lam), and flat at lam     *)
(* when lam does not divide M. ES0, ES2, ES3, ES4 and the U_p dichotomy are  *)
(* hypotheses at the points, in the form of ES0 (ES2 and the dichotomy on HA *)
(* and HA'), with the roots of unity of order lam^n and Qbar's inertia       *)
(* elements at lam. The last clause, the Frobenius charpolys at the primes   *)
(* of S that divide neither M nor lam, is added in FLT/datumfrob.ml.         *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A) (HA':D ring) (inc:A->D) Ulam
    (rbar:(Q->Q)->K^2^2) M S lam (cc:Q->Q).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\ ring_homomorphism(HA,HA') inc /\
        Ulam IN ring_carrier HA' /\
        FINITE S /\ lam IN S /\ (!q. prime q /\ q divides M ==> q IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        cc IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) cc cc =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ring_matrix_det kf (rbar cc) = ring_neg kf (ring_1 kf) /\
        prime lam /\ ~(lam = 2) /\ ~(lam EXP 2 divides M) /\
        (lam divides M
         ==> galois_rep_ordinary_at (subfield_generated k {},k) I
               kf rbar lam) /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace kf (rbar f) = theta(Ttl p) /\
                ring_matrix_det kf (rbar f) = ring_of_num kf p) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> (?(b:C ring) hh jb (rb:(Q->Q)->C^2^2).
                   ring_homomorphism(a,b) hh /\
                   (!x. x IN ring_carrier a /\ hh x = ring_0 b
                        ==> x = ring_0 a) /\
                   (!x. x IN ring_carrier a /\ ring_unit b (hh x)
                        ==> ring_unit a x) /\
                   finite_algebra (a,b) hh /\
                   DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
                   FINITE(ring_carrier(quotient_ring b jb)) /\
                   ring_char b = 0 /\
                   galois_rep_adic (subfield_generated k {},k) I
                     b jb rb /\
                   (!p v m f.
                       prime p /\ ~(p divides M) /\ ~(p IN S) /\
                       valuation_lies_over k (v,m) p /\
                       is_frobenius_at (subfield_generated k {},k) I
                         (v,m) p f
                       ==> ring_matrix_trace b (rb f) = hh(al p) /\
                           ring_matrix_det b (rb f) = ring_of_num b p) /\
                   (!p. prime p /\ ~(p divides M) /\ ~(p = lam)
                        ==> galois_rep_unramified_at
                              (subfield_generated k {},k) I
                              (general_linear_group b) rb p))) /\
        (!v m. valuation_lies_over k (v,m) lam
               ==> ?g a. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m) /\
                         (!x. x IN ring_carrier k /\
                              ring_pow k x lam = ring_1 k
                              ==> g x = ring_pow k x a) /\
                         ~((a == 1) (mod lam))) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> !q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                          ~(q = lam)
                          ==> galois_rep_unipotent_on_inertia_at
                              (subfield_generated k {},k) I a rho q) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring a j)
                    (\g. ring_matrix_map (ring_coset a j) (rho g)) /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> ~(lam divides M)
                      ==> galois_rep_flat_at
                            (subfield_generated k {},k) I a j rho
                            lam) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p) /\
                  lam divides M /\ ~(lam EXP 2 divides M) /\ ~(lam = 2)
                  ==> (?(b:C ring) hh jb chi'.
                         ring_homomorphism(a,b) hh /\
                         DVR b /\ maximal_ideal b jb /\
                         adically_complete b jb /\
                         FINITE(ring_carrier(quotient_ring b jb)) /\
                         ring_char b = 0 /\ ring_of_num b lam IN jb /\
                         ring_homomorphism(HA',b) chi' /\
                         (!t. t IN ring_carrier HA
                              ==> chi'(inc t) = hh(chi t)) /\
                         ring_unit b (chi' Ulam)) \/
                      (!v m. valuation_lies_over k (v,m) lam
                             ==> !w. ring_vector (quotient_ring a j) w /\
                                     ~(w = (lambda i.
                                             ring_0 (quotient_ring a j)))
                                     ==> ?g. g IN group_carrier
                                               (decomposition_group
                                                 (subfield_generated k {},k) I
                                                 (m INTER ring_carrier
                                                   (ring_of_integers k))) /\
                                             ~(ring_matrix_vector_mul
                                                 (quotient_ring a j)
                                                 (ring_matrix_map
                                                   (ring_coset a j) (rho g))
                                                 w IN
                                               ring_vector_line
                                                 (quotient_ring a j) w))) /\
        (!(b:C ring) jb al chi.
            DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
            FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
            ring_of_num b lam IN jb /\
            ring_homomorphism(HA,b) chi /\ (!p. al p = chi(Ttl p)) /\
            (?chi'. ring_homomorphism(HA',b) chi' /\
                    (!t. t IN ring_carrier HA ==> chi'(inc t) = chi t) /\
                    ring_unit b (chi' Ulam))
            ==> !(rho:(Q->Q)->C^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    b jb rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) /\
                  galois_rep_ordinary_at
                    (subfield_generated k {},k) I
                    (quotient_ring b jb)
                    (\g. ring_matrix_map (ring_coset b jb) (rho g)) lam /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace b (rho f) = al p /\
                          ring_matrix_det b (rho f) = ring_of_num b p) /\
                  lam divides M /\ ~(lam = 2)
                  ==> galois_rep_ordinary_at
                        (subfield_generated k {},k) I b rho lam)
        ==> ?rT. galois_rep_adic (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta)) rT /\
                 (!g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                      ==> ring_matrix_map
                            (hecke_local_residue O HA kf pl theta) (rT g) =
                          rbar g) /\
                 (!p v m f.
                    prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p f
                    ==> ring_matrix_trace
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        hecke_local_projection O HA kf pl theta (Ttl p) /\
                        ring_matrix_det
                          (hecke_local_algebra O HA kf pl theta) (rT f) =
                        ring_of_num
                          (hecke_local_algebra O HA kf pl theta) p) /\
                 (!q. prime q /\ ~(q divides M) /\ ~(q = lam)
                      ==> galois_rep_unramified_at
                            (subfield_generated k {},k) I
                            (general_linear_group
                              (hecke_local_algebra O HA kf pl theta)) rT q) /\
                 galois_rep_det_cyclotomic
                   (subfield_generated k {},k) I
                   (hecke_local_algebra O HA kf pl theta)
                   (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                (hecke_local_residue O HA kf pl theta))
                   rT lam /\
                 (!q. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
                      ~(q = lam)
                      ==> galois_rep_unipotent_on_inertia_at
                            (subfield_generated k {},k) I
                            (hecke_local_algebra O HA kf pl theta) rT q) /\
                 (lam divides M
                  ==> galois_rep_ordinary_at
                        (subfield_generated k {},k) I
                        (hecke_local_algebra O HA kf pl theta) rT lam) /\
                 (~(lam divides M)
                  ==> galois_rep_flat_at (subfield_generated k {},k) I
                        (hecke_local_algebra O HA kf pl theta)
                        (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                     (hecke_local_residue O HA kf pl theta))
                        rT lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(kf:K ring) = lam` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(O:B ring,kf:K ring) pl` ASSUME_TAC THENL
     [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf:K ring) pl` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism(O:B ring,kf:K ring) pl`)] THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_char(kf:K ring) = 1)` MP_TAC THENL
     [REWRITE_TAC[RING_CHAR_EQ_1] THEN
      ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING; RESIDUE_MAP_FIELD];
      ASM_SMT_TAC[prime]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
       `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
       `rbar:(Q->Q)->K^2^2`; `M:num`; `S:num->bool`; `lam:num`;
       `cc:Q->Q`] HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
     `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. FINITE b /\
        module_basis integer_ring
          (algebra_module (integer_ring,HA) (ring_of_int (HA:A ring))) b`
  ASSUME_TAC THENL
   [EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
       `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (hecke_local_algebra (O:B ring) (HA:A ring)
                              (kf:K ring) pl theta))
     (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated k {},k) I
      (quotient_ring (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring)
                        pl theta)
         (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                      (hecke_local_residue O HA kf pl theta)))
      (\g. ring_matrix_map
             (ring_coset (hecke_local_algebra O HA kf pl theta)
                (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                             (hecke_local_residue O HA kf pl theta)))
             ((rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2)
                g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
         `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `kf:K ring`;
         `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `rbar:(Q->Q)->K^2^2`]
      GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I
      (hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta)
      (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                   (hecke_local_residue O HA kf pl theta))
      (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) lam`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `S:num->bool`; `lam:num`]
       HECKE_LOCAL_ALGEBRA_DATUM_DET_CYCLOTOMIC) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
         `f:Q->Q`] o check (fun th ->
        can (find_term ((=)
             `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`))
        (concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_matrix_det")) (concl th))) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `M:num`; `S:num->bool`; `lam:num`]
      HECKE_LOCAL_ALGEBRA_DATUM_UNIPOTENT_ON_INERTIA_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
         `HA':D ring`; `inc:A->D`; `Ulam:D`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `M:num`; `S:num->bool`; `lam:num`]
      HECKE_LOCAL_ALGEBRA_DATUM_ORDINARY_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
         `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `kf:K ring`;
         `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `rbar:(Q->Q)->K^2^2`; `lam:num`]
      GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL
       [`k:Q ring`; `O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
         `theta:A->K`; `mb:num`; `w:num->A`; `Ttl:num->A`;
         `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
         `M:num`; `S:num->bool`; `lam:num`]
      HECKE_LOCAL_ALGEBRA_DATUM_FLAT_AT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
