(* ========================================================================= *)
(* Hopf algebras, affine and finite flat group schemes, and Cartier duality. *)
(*                                                                           *)
(* Hopf algebras and affine group schemes (Waterhouse, chapters 1 and 2): a  *)
(* commutative Hopf algebra over r is an r-algebra with comultiplication,    *)
(* counit and antipode, whose laws are stated with the convolution of maps;  *)
(* its points in every r-algebra form a group, naturally (HOPF_POINT_GROUP,  *)
(* Waterhouse 1.3-1.5), and coassociativity takes its textbook form          *)
(* (HOPF_ALGEBRA_COASSOC).                                                   *)
(*                                                                           *)
(* Base change of Hopf algebras (HOPF_POINT_GROUP_BASE_CHANGE, Waterhouse    *)
(* 1.6), finite flat group schemes, free over a PID                          *)
(* (FINITE_FLAT_ALGEBRA_PID), and the characteristic-0 theorem: a finite     *)
(* Hopf algebra over a field of characteristic 0 is reduced                  *)
(* (HOPF_ALGEBRA_CHAR_0_REDUCED, Waterhouse 11.4).                           *)
(*                                                                           *)
(* Cartier duals of finite free Hopf algebras (Waterhouse 2.4): the          *)
(* convolution ring of functionals (CARTIER_RING), its comultiplication      *)
(* through (s (x) s)* = s* (x) s*, counit and antipode                       *)
(* (CARTIER_DUAL_COASSOC, CARTIER_DUAL_COUNIT_ANTIPODE).                     *)
(*                                                                           *)
(* Library/ring_groups.ml gives unit_group, for the points of G_m.           *)
(* ========================================================================= *)

needs "Algebra/algebras.ml";;
needs "Library/ring_groups.ml";;
needs "Library/pidmodules.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/iter.ml";;
needs "Library/tensor.ml";;

(* ------------------------------------------------------------------------- *)
(* Hopf algebras and affine group schemes (Waterhouse, chapters 1 and 2).    *)
(*                                                                           *)
(* A commutative Hopf algebra over r is an r-algebra h: r -> s, as in        *)
(* algebras.ml, with algebra maps d: s -> s (x) s (comultiplication),        *)
(* e: s -> r (counit) and i: s -> s (antipode). Its laws are stated with the *)
(* convolution p * q = [p,q] o d of maps p, q: s -> w, at the generic        *)
(* points: the identity of s for the counit and antipode laws, and the three *)
(* injections of s into (s (x) s) (x) s for coassociativity. The points      *)
(* s -> w then form a group for every r-algebra w, of any type, naturally in *)
(* w (HOPF_POINT_GROUP; Waterhouse 1.3-1.5), and coassociativity takes its   *)
(* textbook form with the associativity isomorphism (HOPF_ALGEBRA_COASSOC).  *)
(* The lifts [p,q], the tensor products of algebra maps and the triple       *)
(* tensor product are in algebras.ml.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The convolution of maps p, q: s -> w along d: s -> s (x) s,               *)
(* p * q = [p,q] o d restricted to the carrier of s (Waterhouse 1.4-1.5; in  *)
(* Sweedler's notation (p * q)(x) = sum p(x1) q(x2)). For algebra maps it is *)
(* an algebra map. It depends only on p and q on the carrier, and it is      *)
(* natural: f o (p * q) = (f o p) * (f o q) on the carrier for an algebra    *)
(* map f: w -> w'. Into w = s' (x) t', (inl o f) * (inr o g) is              *)
(* (f (x) g) o d.                                                            *)
(* ------------------------------------------------------------------------- *)

let hopf_conv = new_definition
 `hopf_conv (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D)
            (d:B->(B#B->A)->bool) (p:B->D) (q:B->D) =
        RESTRICTION (ring_carrier s)
         (tensor_ring_lift (r,s,s,w) (h,h,u) (p,q) o d)`;;

let HOPF_CONV_EXTENSIONAL = prove
 (`!r s w (h:A->B) (u:A->D) d p q.
        hopf_conv (r,s,w) (h,u) d p q IN EXTENSIONAL (ring_carrier s)`,
  REWRITE_TAC[hopf_conv; RESTRICTION_IN_EXTENSIONAL]);;

let HOPF_CONV_EQ = prove
 (`!r s w (h:A->B) (u:A->D) d p q p' q'.
        (!x. x IN ring_carrier s ==> p' x = p x) /\
        (!x. x IN ring_carrier s ==> q' x = q x)
        ==> hopf_conv (r,s,w) (h,u) d p' q' = hopf_conv (r,s,w) (h,u) d p q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hopf_conv] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN ASM_REWRITE_TAC[]);;

let HOPF_CONV = prove
 (`!r s w (h:A->B) (u:A->D) d p q.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q
        ==> algebra_homomorphism (r,s,w) (h,u)
             (hopf_conv (r,s,w) (h,u) d p q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hopf_conv] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tensor_ring (r,s,s) (h:A->B,h)` THEN
  EXISTS_TAC `tensor_ring_inl (r,s,s) (h:A->B,h) o h` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `h:A->B`; `u:A->D`; `p:B->D`; `q:B->D`] TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[]);;

let HOPF_CONV_COMPOSE = prove
 (`!r s w w' (h:A->B) (u:A->D) (u':A->E) d p q f.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q /\
        algebra_homomorphism (r,w,w') (u,u') f
        ==> !x. x IN ring_carrier s
                ==> f(hopf_conv (r,s,w) (h,u) d p q x) =
                    hopf_conv (r,s,w') (h,u') d (f o p) (f o q) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `w':E ring`;
                 `h:A->B`; `h:A->B`; `u:A->D`; `u':A->E`; `p:B->D`; `q:B->D`;
                 `f:D->E`] TENSOR_RING_LIFT_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[]);;

let HOPF_CONV_COMPOSE_EQ = prove
 (`!r s w w' (h:A->B) (u:A->D) (u':A->E) d a b f p q.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,w) (h,u) a /\
        algebra_homomorphism (r,s,w) (h,u) b /\
        algebra_homomorphism (r,w,w') (u,u') f /\
        (!x. x IN ring_carrier s ==> f(a x) = p x) /\
        (!x. x IN ring_carrier s ==> f(b x) = q x)
        ==> !x. x IN ring_carrier s
                ==> f(hopf_conv (r,s,w) (h,u) d a b x) =
                    hopf_conv (r,s,w') (h,u') d p q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `w':E ring`; `h:A->B`;
                 `u:A->D`; `u':A->E`; `d:B->(B#B->A)->bool`; `a:B->D`;
                 `b:B->D`; `f:D->E`] HOPF_CONV_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,w') (h:A->B,u':A->E) d ((f:D->E) o (a:B->D)) (f o b) =
    hopf_conv (r,s,w') (h,u') d p q`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[o_THM]);;

let HOPF_CONV_TENSOR_RING_MAP = prove
 (`!r s s' t' (h:A->B) (h':A->D) (k':A->E) d f g x.
        x IN ring_carrier s
        ==> hopf_conv (r,s,tensor_ring (r,s',t') (h',k'))
                      (h,tensor_ring_inl (r,s',t') (h',k') o h') d
                      (tensor_ring_inl (r,s',t') (h',k') o f)
                      (tensor_ring_inr (r,s',t') (h',k') o g) x =
            tensor_ring_map (r,s,s,s',t') (h,h,h',k') (f,g) (d x)`,
  SIMP_TAC[hopf_conv; tensor_ring_map; RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Hopf algebras (Waterhouse 1.4). hopf_algebra (r,s) h (d,e,i) says that    *)
(* d: s -> s (x) s, e: s -> r and i: s -> s are algebra maps over r and,     *)
(* with * the convolution: (h o e) * id = id = id * (h o e) and              *)
(* i * id = h o e = id * i in w = s (the counit and antipode laws at the     *)
(* generic point id: s -> s); and (j1 * j2) * j3 = j1 * (j2 * j3) in         *)
(* w = (s (x) s) (x) s (coassociativity at the generic triple of points;     *)
(* HOPF_ALGEBRA_COASSOC gives the textbook form). Waterhouse states only the *)
(* left laws; the right ones are included here, as in most texts.            *)
(* ------------------------------------------------------------------------- *)

let hopf_algebra = new_definition
 `hopf_algebra (r:A ring,s:B ring) (h:A->B)
               (d:B->(B#B->A)->bool,e:B->A,i:B->B) <=>
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,r) (h,(\x. x)) e /\
        algebra_homomorphism (r,s,s) (h,h) i /\
        (!x. x IN ring_carrier s
             ==> hopf_conv (r,s,s) (h,h) d (h o e) (\x. x) x = x /\
                 hopf_conv (r,s,s) (h,h) d (\x. x) (h o e) x = x /\
                 hopf_conv (r,s,s) (h,h) d i (\x. x) x = h(e x) /\
                 hopf_conv (r,s,s) (h,h) d (\x. x) i x = h(e x)) /\
        (!x. x IN ring_carrier s
             ==> hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                   (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                   (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                      (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                      (tensor_ring3_inj1 (r,s,s,s) (h,h,h))
                      (tensor_ring3_inj2 (r,s,s,s) (h,h,h)))
                   (tensor_ring3_inj3 (r,s,s,s) (h,h,h)) x =
                 hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                   (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                   (tensor_ring3_inj1 (r,s,s,s) (h,h,h))
                   (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                      (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                      (tensor_ring3_inj2 (r,s,s,s) (h,h,h))
                      (tensor_ring3_inj3 (r,s,s,s) (h,h,h))) x)`;;

(* ------------------------------------------------------------------------- *)
(* The group of points (Waterhouse 1.3-1.5). hopf_points (r,s,w) (h,u) is    *)
(* the set of algebra maps s -> w, EXTENSIONAL on the carrier of s, and      *)
(* hopf_point_group is the group they form under convolution, with identity  *)
(* u o e and inverse p |-> p o i. The laws at the generic points give the    *)
(* group laws in every w (Yoneda: compose with the lift [p,q,v] out of       *)
(* (s (x) s) (x) s, or with p itself), so HOPF_POINT_GROUP holds for         *)
(* algebras w of any type; and an algebra map f: w -> w' induces the group   *)
(* homomorphism p |-> f o p (HOPF_POINT_GROUP_HOMOMORPHISM). A Hopf algebra  *)
(* over a nontrivial ring is nontrivial (HOPF_ALGEBRA_NONTRIVIAL).           *)
(* ------------------------------------------------------------------------- *)

let hopf_points = new_definition
 `hopf_points (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D) =
        {p | p IN EXTENSIONAL (ring_carrier s) /\
             algebra_homomorphism (r,s,w) (h,u) p}`;;

let IN_HOPF_POINTS = prove
 (`!r s w (h:A->B) (u:A->D) p.
        p IN hopf_points (r,s,w) (h,u) <=>
        p IN EXTENSIONAL (ring_carrier s) /\
        algebra_homomorphism (r,s,w) (h,u) p`,
  REWRITE_TAC[hopf_points; IN_ELIM_THM]);;

let HOPF_POINTS_IDENTITY = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> RESTRICTION (ring_carrier s) (\x. x) IN hopf_points (r,s,s) (h,h)`,
  SIMP_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL;
           ALGEBRA_HOMOMORPHISM_RESTRICTION; ALGEBRA_HOMOMORPHISM_ID]);;

let HOPF_CONV_ASSOC = prove
 (`!r s w (h:A->B) (u:A->D) d e i p q v.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q /\
        algebra_homomorphism (r,s,w) (h,u) v
        ==> hopf_conv (r,s,w) (h,u) d (hopf_conv (r,s,w) (h,u) d p q) v =
            hopf_conv (r,s,w) (h,u) d p (hopf_conv (r,s,w) (h,u) d q v)`,
  REWRITE_TAC[hopf_algebra] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `w:D ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`; `u:A->D`; `p:B->D`; `q:B->D`;
                 `v:B->D`] TENSOR_RING3_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`] TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier s
         ==> tensor_ring3_lift (r,s,s,s,w) (h:A->B,h,h,u:A->D) (p:B->D,q,v)
           (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
            (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
            (d:B->(B#B->A)->bool) (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
            (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)) y) =
             hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool) (p:B->D)
               (q:B->D) y) /\
    (!y. y IN ring_carrier s
         ==> tensor_ring3_lift (r,s,s,s,w) (h:A->B,h,h,u:A->D) (p:B->D,q,v)
           (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
            (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
            (d:B->(B#B->A)->bool) (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h))
            (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)) y) =
             hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool) (q:B->D)
               (v:B->D) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV_COMPOSE_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier s
         ==> tensor_ring3_lift (r,s,s,s,w) (h:A->B,h,h,u:A->D) (p:B->D,q,v)
           (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
            (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
            (d:B->(B#B->A)->bool)
            (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
             (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
             (d:B->(B#B->A)->bool) (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
             (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)))
            (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)) y) =
             hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool)
               (hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool) (p:B->D)
                (q:B->D)) (v:B->D) y) /\
    (!y. y IN ring_carrier s
         ==> tensor_ring3_lift (r,s,s,s,w) (h:A->B,h,h,u:A->D) (p:B->D,q,v)
           (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
            (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
            (d:B->(B#B->A)->bool) (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
            (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
             (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
             (d:B->(B#B->A)->bool) (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h))
             (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h))) y) =
             hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool) (p:B->D)
               (hopf_conv (r,s,w) (h:A->B,u:A->D) (d:B->(B#B->A)->bool) (q:B->D)
                (v:B->D)) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV_COMPOSE_EQ THEN
    ASM_SIMP_TAC[HOPF_CONV];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THENL
   [ASM_SMT_TAC[]; ASM_REWRITE_TAC[hopf_conv; RESTRICTION]]);;

let HOPF_CONV_IDENTITY = prove
 (`!r s w (h:A->B) (u:A->D) d e i p.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        p IN hopf_points (r,s,w) (h,u)
        ==> hopf_conv (r,s,w) (h,u) d (RESTRICTION (ring_carrier s) (u o e))
                      p = p /\
            hopf_conv (r,s,w) (h,u) d p
                      (RESTRICTION (ring_carrier s) (u o e)) = p`,
  REWRITE_TAC[hopf_algebra; IN_HOPF_POINTS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (e:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] ALGEBRA_HOMOMORPHISM_ID) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s
          ==> (p:B->D)((h:A->B)((e:B->A) x)) =
              RESTRICTION (ring_carrier s) ((u:A->D) o e) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    UNDISCH_TAC `algebra_homomorphism (r,s,w) (h:A->B,u:A->D) p` THEN
    UNDISCH_TAC `algebra_homomorphism (r,s,r) (h:A->B,(\x:A. x)) e` THEN
    REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier s:B->bool` THEN
  ASM_REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                   `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`;
                   `(h:A->B) o (e:B->A)`; `\x:B. x`; `p:B->D`;
                   `RESTRICTION (ring_carrier s) ((u:A->D) o (e:B->A))`;
                   `p:B->D`] HOPF_CONV_COMPOSE_EQ);
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                   `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`;
                   `\x:B. x`; `(h:A->B) o (e:B->A)`; `p:B->D`; `p:B->D`;
                   `RESTRICTION (ring_carrier s) ((u:A->D) o (e:B->A))`]
           HOPF_CONV_COMPOSE_EQ)] THEN
  ASM_SIMP_TAC[o_THM] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_SIMP_TAC[]);;

let HOPF_CONV_INVERSE = prove
 (`!r s w (h:A->B) (u:A->D) d e i p.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        p IN hopf_points (r,s,w) (h,u)
        ==> hopf_conv (r,s,w) (h,u) d (RESTRICTION (ring_carrier s) (p o i))
                      p = RESTRICTION (ring_carrier s) (u o e) /\
            hopf_conv (r,s,w) (h,u) d p
                      (RESTRICTION (ring_carrier s) (p o i)) =
            RESTRICTION (ring_carrier s) (u o e)`,
  REWRITE_TAC[hopf_algebra; IN_HOPF_POINTS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] ALGEBRA_HOMOMORPHISM_ID) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s
          ==> (p:B->D)((h:A->B)((e:B->A) x)) =
              RESTRICTION (ring_carrier s) ((u:A->D) o e) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    UNDISCH_TAC `algebra_homomorphism (r,s,w) (h:A->B,u:A->D) p` THEN
    UNDISCH_TAC `algebra_homomorphism (r,s,r) (h:A->B,(\x:A. x)) e` THEN
    REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier s:B->bool` THEN
  REWRITE_TAC[HOPF_CONV_EXTENSIONAL; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                   `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`;
                   `i:B->B`; `\x:B. x`; `p:B->D`;
                   `RESTRICTION (ring_carrier s) ((p:B->D) o (i:B->B))`;
                   `p:B->D`] HOPF_CONV_COMPOSE_EQ);
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                   `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`;
                   `\x:B. x`; `i:B->B`; `p:B->D`; `p:B->D`;
                   `RESTRICTION (ring_carrier s) ((p:B->D) o (i:B->B))`]
           HOPF_CONV_COMPOSE_EQ)] THEN
  ASM_SIMP_TAC[o_THM; RESTRICTION] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_SIMP_TAC[]);;

let HOPF_ALGEBRA_NONTRIVIAL = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ ~trivial_ring r ==> ~trivial_ring s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:B->A`; `s:B ring`; `r:A ring`]
    RING_HOMOMORPHISM_FROM_TRIVIAL_RING) THEN
  ASM_REWRITE_TAC[]);;

let hopf_point_group = new_definition
 `hopf_point_group (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D)
                   (d:B->(B#B->A)->bool,e:B->A,i:B->B) =
        group(hopf_points (r,s,w) (h,u),
              RESTRICTION (ring_carrier s) (u o e),
              (\p. RESTRICTION (ring_carrier s) (p o i)),
              hopf_conv (r,s,w) (h,u) d)`;;

let HOPF_POINT_GROUP = prove
 (`!r s w (h:A->B) (u:A->D) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u
        ==> group_carrier(hopf_point_group (r,s,w) (h,u) (d,e,i)) =
            hopf_points (r,s,w) (h,u) /\
            group_id(hopf_point_group (r,s,w) (h,u) (d,e,i)) =
            RESTRICTION (ring_carrier s) (u o e) /\
            group_inv(hopf_point_group (r,s,w) (h,u) (d,e,i)) =
            (\p. RESTRICTION (ring_carrier s) (p o i)) /\
            group_mul(hopf_point_group (r,s,w) (h,u) (d,e,i)) =
            hopf_conv (r,s,w) (h,u) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl hopf_point_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM hopf_point_group] THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
    REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL;
                HOPF_CONV_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
      X_GEN_TAC `p:B->D` THEN STRIP_TAC THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC HOPF_CONV_ASSOC THEN
      MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:B->D` THEN STRIP_TAC THEN
      MATCH_MP_TAC HOPF_CONV_IDENTITY THEN
      EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[IN_HOPF_POINTS];
      X_GEN_TAC `p:B->D` THEN STRIP_TAC THEN
      MATCH_MP_TAC HOPF_CONV_INVERSE THEN ASM_REWRITE_TAC[IN_HOPF_POINTS]];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let HOPF_POINT_GROUP_HOMOMORPHISM = prove
 (`!r s w w' (h:A->B) (u:A->D) (u':A->E) d e i f.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,w,w') (u,u') f
        ==> group_homomorphism (hopf_point_group (r,s,w) (h,u) (d,e,i),
                                hopf_point_group (r,s,w') (h,u') (d,e,i))
                               (\p. RESTRICTION (ring_carrier s) (f o p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,w') (u':A->E)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ALGEBRA_STRUCTURE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; HOPF_POINT_GROUP; SUBSET; FORALL_IN_IMAGE;
               IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`w:D ring`; `u:A->D`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:B->D`; `q:B->D`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier s:B->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; HOPF_CONV_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `w':E ring`; `h:A->B`;
                   `u:A->D`; `u':A->E`; `d:B->(B#B->A)->bool`; `p:B->D`;
                   `q:B->D`; `f:D->E`;
                   `RESTRICTION (ring_carrier s) ((f:D->E) o (p:B->D))`;
                   `RESTRICTION (ring_carrier s) ((f:D->E) o (q:B->D))`]
           HOPF_CONV_COMPOSE_EQ) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Coassociativity in the textbook form (Waterhouse 1.4):                    *)
(* alpha o (d (x) id) o d = (id (x) d) o d on the carrier, for the           *)
(* associativity isomorphism alpha. In the generic law j1 * j2 = inl o d, so *)
(* its left side is (d (x) id) o d; and                                      *)
(* alpha o (j1 * (j2 * j3)) = inl * (inr o d), which is (id (x) d) o d.      *)
(* ------------------------------------------------------------------------- *)

let HOPF_ALGEBRA_COASSOC = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s
        ==> tensor_ring_assoc (r,s,s,s) (h,h,h)
             (tensor_ring_map (r,s,s,tensor_ring (r,s,s) (h,h),s)
                (h,h,tensor_ring_inl (r,s,s) (h,h) o h,h) (d,(\x. x)) (d x)) =
            tensor_ring_map (r,s,s,s,tensor_ring (r,s,s) (h,h))
              (h,h,h,tensor_ring_inl (r,s,s) (h,h) o h) ((\x. x),d) (d x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [hopf_algebra] th)) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`] TENSOR_RING3_INJ) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`]
         ALGEBRA_ISOMORPHISM_TENSOR_RING_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(d:B->(B#B->A)->bool) x IN
                ring_carrier(tensor_ring (r,s,s) (h:A->B,h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h:A->B,h))
                 (h,tensor_ring_inl (r,s,s) (h:A->B,h) o h)
                 (d:B->(B#B->A)->bool)` THEN
    SIMP_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,tensor_ring (r,s,s) (h:A->B,h))
                (tensor_ring_inl (r,s,s) (h:A->B,h) o h)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s ==> hopf_conv
    (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
    (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h) (d:B->(B#B->A)->bool)
    (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
    (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)) y = tensor_ring_inl
    (r,tensor_ring (r,s,s) (h:A->B,h),s)
    (tensor_ring_inl (r,s,s) (h:A->B,h) o h,h) (d y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
                   `tensor_ring3 (r,s,s,s) (h:A->B,h,h)`; `h:A->B`;
                   `h:A->B`; `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h`;
                   `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring_inl (r,tensor_ring (r,s,s) (h:A->B,h),s)
                    (tensor_ring_inl (r,s,s) (h:A->B,h) o h,h)`]
           TENSOR_RING_LIFT_UNIQUE) THEN
    ASM_REWRITE_TAC[tensor_ring3_inj1; tensor_ring3_inj2;
                    tensor_ring3; o_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[tensor_ring3_inj1; tensor_ring3_inj2;
                                  tensor_ring3]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h:A->B,h))
                   (h,tensor_ring_inl (r,s,s) (h:A->B,h) o h)
                   (d:B->(B#B->A)->bool)` THEN
      SIMP_TAC[algebra_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s ==> tensor_ring_assoc (r,s,s,s) (h:A->B,h,h)
    (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
     (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h) (d:B->(B#B->A)->bool)
     (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h))
     (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)) y) = tensor_ring_inr
    (r,s,tensor_ring (r,s,s) (h:A->B,h))
    (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) (d y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM] THEN
    SUBGOAL_THEN `(d:B->(B#B->A)->bool) y IN
                  ring_carrier(tensor_ring (r,s,s) (h:A->B,h))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h:A->B,h))
                   (h,tensor_ring_inl (r,s,s) (h:A->B,h) o h)
                   (d:B->(B#B->A)->bool)` THEN
      SIMP_TAC[algebra_homomorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
                   `tensor_ring3 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring (r,s,tensor_ring (r,s,s) (h:A->B,h))
                    (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h)`;
                   `h:A->B`; `h:A->B`;
                   `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h`;
                   `tensor_ring_inl (r,s,tensor_ring (r,s,s) (h:A->B,h))
                    (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o h`;
                   `tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring_assoc (r,s,s,s) (h:A->B,h,h)`]
                     TENSOR_RING_LIFT_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
                   `tensor_ring (r,s,tensor_ring (r,s,s) (h:A->B,h))
                    (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h)`; `h:A->B`;
                   `h:A->B`; `tensor_ring_inl
                              (r,s,tensor_ring (r,s,s) (h:A->B,h))
                              (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o
                              h`; `tensor_ring_assoc (r,s,s,s) (h:A->B,h,h) o
                                   tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring_assoc (r,s,s,s) (h:A->B,h,h) o tensor_ring3_inj3
                    (r,s,s,s) (h:A->B,h,h)`;
                   `tensor_ring_inr (r,s,tensor_ring (r,s,s) (h:A->B,h))
                    (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h)`]
                     TENSOR_RING_LIFT_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC
        [`tensor_ring3 (r,s,s,s) (h:A->B,h,h)`;
         `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th])];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=)
                                     `tensor_ring3_inj3 (r,s,s,s)
                                      (h:A->B,h,h)`)) (concl th) &&
                     not(can (find_term
                              ((=) `tensor_ring_assoc (r,s,s,s) (h:A->B,h,h)`))
                         (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
    (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h) (d:B->(B#B->A)->bool)
    (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
     (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h) (d:B->(B#B->A)->bool)
     (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
     (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)))
    (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)) x =
    tensor_ring_map (r,s,s,tensor_ring (r,s,s) (h:A->B,h),s)
      (h,h,tensor_ring_inl (r,s,s) (h:A->B,h) o h,h)
      (d:B->(B#B->A)->bool,(\x:B. x)) (d x)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
      (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
      (d:B->(B#B->A)->bool)
      (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
       (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
       (d:B->(B#B->A)->bool) (tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h))
       (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h)))
      (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h)) = hopf_conv
      (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
      (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
      (d:B->(B#B->A)->bool)
      (tensor_ring_inl (r,tensor_ring (r,s,s) (h:A->B,h),s)
       (tensor_ring_inl (r,s,s) (h:A->B,h) o h,h) o d)
      (tensor_ring_inr (r,tensor_ring (r,s,s) (h:A->B,h),s)
       (tensor_ring_inl (r,s,s) (h:A->B,h) o h,h) o (\x:B. x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[o_THM; tensor_ring3_inj3];
      ALL_TAC] THEN
    REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; GSYM o_ASSOC] THEN
    MATCH_MP_TAC HOPF_CONV_TENSOR_RING_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring3 (r,s,s,s) (h:A->B,h,h)`;
                 `tensor_ring (r,s,tensor_ring (r,s,s) (h:A->B,h))
                  (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h)`; `h:A->B`;
                 `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h`;
                 `tensor_ring_inl (r,s,tensor_ring (r,s,s) (h:A->B,h))
                  (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o h`;
                 `d:B->(B#B->A)->bool`;
                 `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h)`;
                 `hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
                  (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
                  (d:B->(B#B->A)->bool)
                  (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h))
                  (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h))`;
                 `tensor_ring_assoc (r,s,s,s) (h:A->B,h,h)`]
         HOPF_CONV_COMPOSE) THEN
  ASM_SIMP_TAC[HOPF_CONV] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring (r,s,tensor_ring (r,s,s) (h:A->B,h))
               (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h))
    (h:A->B,tensor_ring_inl (r,s,tensor_ring (r,s,s) (h:A->B,h))
     (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o h) (d:B->(B#B->A)->bool)
    (tensor_ring_assoc (r,s,s,s) (h:A->B,h,h) o tensor_ring3_inj1 (r,s,s,s)
     (h:A->B,h,h)) (tensor_ring_assoc (r,s,s,s) (h:A->B,h,h) o hopf_conv
                    (r,s,tensor_ring3 (r,s,s,s) (h:A->B,h,h))
                    (h:A->B,tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h)
                    (d:B->(B#B->A)->bool)
                    (tensor_ring3_inj2 (r,s,s,s) (h:A->B,h,h))
                    (tensor_ring3_inj3 (r,s,s,s) (h:A->B,h,h))) =
    hopf_conv (r,s,tensor_ring (r,s,tensor_ring (r,s,s) (h:A->B,h))
               (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h))
      (h:A->B,tensor_ring_inl (r,s,tensor_ring (r,s,s) (h:A->B,h))
       (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o h)
      (d:B->(B#B->A)->bool)
      (tensor_ring_inl (r,s,tensor_ring (r,s,s) (h:A->B,h))
       (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o (\x:B. x))
      (tensor_ring_inr (r,s,tensor_ring (r,s,s) (h:A->B,h))
       (h:A->B,tensor_ring_inl (r,s,s) (h:A->B,h) o h) o d)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC HOPF_CONV_TENSOR_RING_MAP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* First consequences in the groups of points: the counit and the antipode   *)
(* are determined by d (they give the identity and the inverses), e o i = e  *)
(* (the inverse of the identity is the identity), and i o i = id (the        *)
(* inverse of the inverse of the generic point; s is commutative). The       *)
(* counit is a point in every w. Convolution with p o i cancels p: (p o i) * *)
(* (p * q) = q = p * ((p o i) * q) (HOPF_CONV_INVERSE_CANCEL).               *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_COUNIT = prove
 (`!r s w (h:A->B) (u:A->D) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u
        ==> RESTRICTION (ring_carrier s) (u o e) IN hopf_points (r,s,w) (h,u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOPF_POINT_GROUP) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
  REWRITE_TAC[GROUP_ID]);;

let HOPF_ANTIPODE_UNIQUE = prove
 (`!r s (h:A->B) d e i i'.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_algebra (r,s) h (d,e,i')
        ==> !x. x IN ring_carrier s ==> i' x = i x`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [hopf_algebra] (CONJUNCT1 th)) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [hopf_algebra] (CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
         HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hopf_point_group (r,s,s) (h:A->B,h) (d,e:B->A,i:B->B)`;
                 `RESTRICTION (ring_carrier s) (i':B->B)`;
                 `RESTRICTION (ring_carrier s) (\x:B. x)`]
         GROUP_RINV_UNIQUE) THEN
  ASM_SIMP_TAC[HOPF_POINTS_IDENTITY; IN_HOPF_POINTS;
               RESTRICTION_IN_EXTENSIONAL;
               ALGEBRA_HOMOMORPHISM_RESTRICTION] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier s:B->bool` THEN
    REWRITE_TAC[HOPF_CONV_EXTENSIONAL; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `d:B->(B#B->A)->bool`; `i':B->B`; `\x:B. x`;
                   `RESTRICTION (ring_carrier s) (i':B->B)`;
                   `RESTRICTION (ring_carrier s) (\x:B. x)`] HOPF_CONV_EQ) THEN
    REWRITE_TAC[RESTRICTION] THEN SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B->B) x IN ring_carrier s` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `algebra_homomorphism (r,s,s) (h:A->B,h) (i:B->B)` THEN
      SIMP_TAC[algebra_homomorphism];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN MESON_TAC[]]);;

let HOPF_COUNIT_UNIQUE = prove
 (`!r s (h:A->B) d e i e' i'.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_algebra (r,s) h (d,e',i')
        ==> !x. x IN ring_carrier s ==> e' x = e x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) ((\x:A. x) o (e:B->A)) IN
    hopf_points (r,s,r) (h:A->B,(\x:A. x)) /\
    RESTRICTION (ring_carrier s) ((\x:A. x) o (e':B->A)) IN
    hopf_points (r,s,r) (h:A->B,(\x:A. x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOPF_POINTS_COUNIT THEN
    EXISTS_TAC `d:B->(B#B->A)->bool` THENL
     [EXISTS_TAC `i:B->B`; EXISTS_TAC `i':B->B`] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `RESTRICTION (ring_carrier s) ((\x:A. x) o (e':B->A))`]
         HOPF_CONV_IDENTITY) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e':B->A`; `i':B->B`;
                 `RESTRICTION (ring_carrier s) ((\x:A. x) o (e:B->A))`]
         HOPF_CONV_IDENTITY) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(AP_THM th `x:B`)) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN MESON_TAC[]);;

let HOPF_ANTIPODE_IN_CARRIER = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s
        ==> i x IN ring_carrier s`,
  REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
  SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let HOPF_CONV_INVERSE_CANCEL = prove
 (`!r s w (h:A->B) (u:A->D) d e i p q.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q
        ==> !x. x IN ring_carrier s
                ==> hopf_conv (r,s,w) (h,u) d (p o i)
                     (hopf_conv (r,s,w) (h,u) d p q) x = q x /\
                    hopf_conv (r,s,w) (h,u) d p
                     (hopf_conv (r,s,w) (h,u) d (p o i) q) x = q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `algebra_homomorphism (r,s,w) (h:A->B,u:A->D) (p o (i:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) (p:B->D) IN hopf_points (r,s,w)
    (h:A->B,u:A->D) /\
    RESTRICTION (ring_carrier s) (q:B->D) IN hopf_points (r,s,w) (h,u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL;
                 ALGEBRA_HOMOMORPHISM_RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `RESTRICTION (ring_carrier s) (p:B->D)`]
                   HOPF_CONV_INVERSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `RESTRICTION (ring_carrier s) (q:B->D)`]
                   HOPF_CONV_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `(p:B->D) o (i:B->B)`; `p:B->D`; `q:B->D`]
                     HOPF_CONV_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
       `hopf_conv (r,s,w) (h:A->B,u:A->D) d ((p:B->D) o (i:B->B)) p =
        RESTRICTION (ring_carrier s) (u o (e:B->A))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `hopf_conv (r,s,w) (h:A->B,u:A->D) d
           (RESTRICTION (ring_carrier s)
             (RESTRICTION (ring_carrier s) (p:B->D) o (i:B->B)))
           (RESTRICTION (ring_carrier s) p)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION; o_THM] THEN
          ASM_SMT_TAC[HOPF_ANTIPODE_IN_CARRIER];
          ASM_REWRITE_TAC[]];
        TRANS_TAC EQ_TRANS
         `hopf_conv (r,s,w) (h:A->B,u:A->D) d
           (RESTRICTION (ring_carrier s) (u o (e:B->A)))
           (RESTRICTION (ring_carrier s) (q:B->D)) x` THEN
        CONJ_TAC THENL
         [AP_THM_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION];
          ASM_REWRITE_TAC[RESTRICTION]]];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `p:B->D`; `(p:B->D) o (i:B->B)`; `q:B->D`]
                     HOPF_CONV_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `hopf_conv (r,s,w) (h:A->B,u:A->D) d (p:B->D) (p o (i:B->B)) =
        RESTRICTION (ring_carrier s) (u o (e:B->A))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `hopf_conv (r,s,w) (h:A->B,u:A->D) d
           (RESTRICTION (ring_carrier s) p)
           (RESTRICTION (ring_carrier s)
             (RESTRICTION (ring_carrier s) (p:B->D) o (i:B->B)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION; o_THM] THEN
          ASM_SMT_TAC[HOPF_ANTIPODE_IN_CARRIER];
          ASM_REWRITE_TAC[]];
        TRANS_TAC EQ_TRANS
         `hopf_conv (r,s,w) (h:A->B,u:A->D) d
           (RESTRICTION (ring_carrier s) (u o (e:B->A)))
           (RESTRICTION (ring_carrier s) (q:B->D)) x` THEN
        CONJ_TAC THENL
         [AP_THM_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION];
          ASM_REWRITE_TAC[RESTRICTION]]]]);;

let HOPF_COUNIT_ANTIPODE = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s ==> e(i x) = e x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(i:B->B) x IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[HOPF_ANTIPODE_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
         HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `hopf_point_group (r,s,r) (h:A->B,(\x:A. x))
                                 (d,e:B->A,i:B->B)` GROUP_INV_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

let HOPF_ANTIPODE_INVOLUTION = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s ==> i(i x) = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(i:B->B) x IN ring_carrier s /\ i(i x) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HOPF_ANTIPODE_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,s:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
         HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hopf_point_group (r,s,s) (h:A->B,h) (d,e:B->A,i:B->B)`;
                 `RESTRICTION (ring_carrier s) (\x:B. x)`] GROUP_INV_INV) THEN
  ASM_SIMP_TAC[HOPF_POINTS_IDENTITY] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Hopf algebras given by generators. If s is generated as an r-algebra by   *)
(* g, two algebra maps out of s that agree on g agree, so the Hopf laws need *)
(* only be checked on g (HOPF_ALGEBRA_GENERATORS). The convolution of        *)
(* algebra maps is p x + q x at a primitive element                          *)
(* (d x = x (x) 1 + 1 (x) x) and p x * q x at a grouplike one                *)
(* (d x = x (x) x).                                                          *)
(* ------------------------------------------------------------------------- *)

let HOPF_CONV_APPLY = prove
 (`!r s w (h:A->B) (u:A->D) d p q x.
        x IN ring_carrier s
        ==> hopf_conv (r,s,w) (h,u) d p q x =
            tensor_ring_lift (r,s,s,w) (h,h,u) (p,q) (d x)`,
  SIMP_TAC[hopf_conv; RESTRICTION; o_THM]);;

let ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS = prove
 (`!r s w (h:A->B) (u:A->D) g f f'.
        ring_carrier(subring_generated s (IMAGE h (ring_carrier r) UNION g)) =
        ring_carrier s /\
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,s,w) (h,u) f' /\
        (!x. x IN g /\ x IN ring_carrier s ==> f x = f' x)
        ==> !x. x IN ring_carrier s ==> f x = f' x`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HOPF_ALGEBRA_GENERATORS = prove
 (`!r s (h:A->B) d e i g.
        ring_homomorphism(r,s) h /\ g SUBSET ring_carrier s /\
        ring_carrier(subring_generated s (IMAGE h (ring_carrier r) UNION g)) =
        ring_carrier s /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,r) (h,(\x. x)) e /\
        algebra_homomorphism (r,s,s) (h,h) i /\
        (!x. x IN g
             ==> hopf_conv (r,s,s) (h,h) d (h o e) (\x. x) x = x /\
                 hopf_conv (r,s,s) (h,h) d (\x. x) (h o e) x = x /\
                 hopf_conv (r,s,s) (h,h) d i (\x. x) x = h(e x) /\
                 hopf_conv (r,s,s) (h,h) d (\x. x) i x = h(e x) /\
                 hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                   (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                   (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                      (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                      (tensor_ring3_inj1 (r,s,s,s) (h,h,h))
                      (tensor_ring3_inj2 (r,s,s,s) (h,h,h)))
                   (tensor_ring3_inj3 (r,s,s,s) (h,h,h)) x =
                 hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                   (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                   (tensor_ring3_inj1 (r,s,s,s) (h,h,h))
                   (hopf_conv (r,s,tensor_ring3 (r,s,s,s) (h,h,h))
                      (h,tensor_ring3_inj1 (r,s,s,s) (h,h,h) o h) d
                      (tensor_ring3_inj2 (r,s,s,s) (h,h,h))
                      (tensor_ring3_inj3 (r,s,s,s) (h,h,h))) x)
        ==> hopf_algebra (r,s) h (d,e,i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[hopf_algebra] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`] TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (e:B->A)) /\
    algebra_homomorphism (r,s,s) (h,h) (\x:B. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h,h) (\x:B. (h:A->B)((e:B->A) x))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM o_DEF]; ALL_TAC] THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THENL
   [MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`; `h:A->B`];
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`; `h:A->B`];
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`; `h:A->B`];
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`; `h:A->B`];
    MAP_EVERY EXISTS_TAC
      [`r:A ring`; `tensor_ring3 (r,s,s,s) (h:A->B,h,h)`; `h:A->B`;
                          `tensor_ring3_inj1 (r,s,s,s) (h:A->B,h,h) o h`]] THEN
  EXISTS_TAC `g:B->bool` THEN
  ASM_SIMP_TAC[HOPF_CONV; ETA_AX] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[]);;

let HOPF_CONV_PRIMITIVE = prove
 (`!r s w (h:A->B) (u:A->D) d p q x.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q /\
        x IN ring_carrier s /\
        d x = ring_add (tensor_ring (r,s,s) (h,h))
                       (tensor_ring_inl (r,s,s) (h,h) x)
                       (tensor_ring_inr (r,s,s) (h,h) x)
        ==> hopf_conv (r,s,w) (h,u) d p q x = ring_add w (p x) (q x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `h:A->B`; `u:A->D`; `p:B->D`; `q:B->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,s,s) (h:A->B,h) x IN
    ring_carrier(tensor_ring (r,s,s) (h,h)) /\
    tensor_ring_inr (r,s,s) (h:A->B,h) x IN
    ring_carrier(tensor_ring (r,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th])]);;

let HOPF_CONV_GROUPLIKE = prove
 (`!r s w (h:A->B) (u:A->D) d p q x.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q /\
        x IN ring_carrier s /\
        d x = ring_mul (tensor_ring (r,s,s) (h,h))
                       (tensor_ring_inl (r,s,s) (h,h) x)
                       (tensor_ring_inr (r,s,s) (h,h) x)
        ==> hopf_conv (r,s,w) (h,u) d p q x = ring_mul w (p x) (q x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `h:A->B`; `u:A->D`; `p:B->D`; `q:B->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,s,s) (h:A->B,h) x IN
    ring_carrier(tensor_ring (r,s,s) (h,h)) /\
    tensor_ring_inr (r,s,s) (h:A->B,h) x IN
    ring_carrier(tensor_ring (r,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])]);;

(* ------------------------------------------------------------------------- *)
(* The additive group G_a (Waterhouse 1.4-1.5): r[x] with x primitive,       *)
(* e x = 0 and i x = -x. Its points in w form the additive group of w        *)
(* (GA_POINT_GROUP).                                                         *)
(* ------------------------------------------------------------------------- *)

let ga_comul = new_definition
 `ga_comul (r:A ring) =
        poly_extend (r,tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                                   (poly_const r,poly_const r))
         (tensor_ring_inl (r,poly_ring r (:1),poly_ring r (:1))
                          (poly_const r,poly_const r) o poly_const r)
         (\v. ring_add (tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                                    (poly_const r,poly_const r))
                (tensor_ring_inl (r,poly_ring r (:1),poly_ring r (:1))
                                 (poly_const r,poly_const r) (poly_var r v))
                (tensor_ring_inr (r,poly_ring r (:1),poly_ring r (:1))
                                 (poly_const r,poly_const r) (poly_var r v)))`;;

let ga_counit = new_definition
 `ga_counit (r:A ring) = poly_extend (r,r) (\x. x) (\v:1. ring_0 r)`;;

let ga_antipode = new_definition
 `ga_antipode (r:A ring) =
        poly_extend (r,poly_ring r (:1)) (poly_const r)
                    (\v. ring_neg (poly_ring r (:1)) (poly_var r v))`;;

let GA_HOPF_MAPS = prove
 (`!r:A ring.
        algebra_homomorphism
         (r,poly_ring r (:1),
          tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                      (poly_const r,poly_const r))
         (poly_const r,
          tensor_ring_inl (r,poly_ring r (:1),poly_ring r (:1))
                          (poly_const r,poly_const r) o poly_const r)
         (ga_comul r) /\
        algebra_homomorphism (r,poly_ring r (:1),r) (poly_const r,(\x. x))
                             (ga_counit r) /\
        algebra_homomorphism (r,poly_ring r (:1),poly_ring r (:1))
                             (poly_const r,poly_const r) (ga_antipode r) /\
        ga_comul r (poly_var r one) =
        ring_add (tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                              (poly_const r,poly_const r))
          (tensor_ring_inl (r,poly_ring r (:1),poly_ring r (:1))
                           (poly_const r,poly_const r) (poly_var r one))
          (tensor_ring_inr (r,poly_ring r (:1),poly_ring r (:1))
                           (poly_const r,poly_const r) (poly_var r one)) /\
        ga_counit r (poly_var r one) = ring_0 r /\
        ga_antipode r (poly_var r one) =
        ring_neg (poly_ring r (:1)) (poly_var r one)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (r,tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                    (poly_const r,poly_const r))
     (tensor_ring_inl (r,poly_ring (r:A ring) (:1),poly_ring r (:1))
                      (poly_const r,poly_const r) o poly_const r) /\
    tensor_ring_inl (r,poly_ring (r:A ring) (:1),poly_ring r (:1))
                    (poly_const r,poly_const r) (poly_var r one) IN
    ring_carrier(tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                             (poly_const r,poly_const r)) /\
    tensor_ring_inr (r,poly_ring (r:A ring) (:1),poly_ring r (:1))
                    (poly_const r,poly_const r) (poly_var r one) IN
    ring_carrier(tensor_ring (r,poly_ring r (:1),poly_ring r (:1))
                             (poly_const r,poly_const r))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
      SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
               RING_HOMOMORPHISM_TENSOR_RING_INL];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
      SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV;
               RING_HOMOMORPHISM_TENSOR_RING_INL];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
      SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV;
               RING_HOMOMORPHISM_TENSOR_RING_INR]];
    ALL_TAC] THEN
  REWRITE_TAC[ga_comul; ga_counit; ga_antipode] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_ADD; RING_0; RING_NEG; POLY_VAR_UNIV;
               RING_HOMOMORPHISM_ID; RING_HOMOMORPHISM_POLY_CONST;
               FORALL_ONE_THM; IN_UNIV]);;

let HOPF_ALGEBRA_GA = prove
 (`!r:A ring.
        hopf_algebra (r,poly_ring r (:1)) (poly_const r)
                     (ga_comul r,ga_counit r,ga_antipode r)`,
  GEN_TAC THEN MATCH_MP_TAC HOPF_ALGEBRA_GENERATORS THEN
  EXISTS_TAC `{poly_var (r:A ring) one}` THEN
  MP_TAC(ISPEC `r:A ring` GA_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SING_SUBSET; POLY_VAR_UNIV;
                  FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `IMAGE (f:A->B) s UNION {a} = a INSERT IMAGE f s`] THEN
    REWRITE_TAC[POLY_SUBRING_GENERATED_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:1)`;
                 `poly_ring (r:A ring) (:1)`; `poly_ring (r:A ring) (:1)`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `poly_const (r:A ring):A->(1->num)->A`;
                 `poly_const (r:A ring):A->(1->num)->A`] TENSOR_RING3_INJ) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,poly_ring r (:1),poly_ring r (:1))
      (poly_const r,poly_const r)
      (poly_const (r:A ring) o ga_counit r) /\
    algebra_homomorphism (r,poly_ring r (:1),poly_ring r (:1))
      (poly_const r,poly_const r) (\x:(1->num)->A. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP;
                 RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_PRIMITIVE; HOPF_CONV; POLY_VAR_UNIV; o_THM;
               RING_HOMOMORPHISM_POLY_CONST] THEN
  SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
            (ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_ADD_LNEG; RING_ADD_RNEG;
           POLY_VAR_UNIV; RING_NEG] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_ASSOC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN REWRITE_TAC[POLY_VAR_UNIV] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  ASM_REWRITE_TAC[]);;

let GA_POINT_GROUP = prove
 (`!r w (u:A->D).
        ring_homomorphism(r,w) u
        ==> group_isomorphism
             (hopf_point_group (r,poly_ring r (:1),w) (poly_const r,u)
                               (ga_comul r,ga_counit r,ga_antipode r),
              ring_additive_group w)
             (\p. p(poly_var r one))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:1)`; `w:D ring`;
                 `poly_const (r:A ring):A->(1->num)->A`; `u:A->D`;
                 `ga_comul (r:A ring)`; `ga_counit (r:A ring)`;
                 `ga_antipode (r:A ring)`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[HOPF_ALGEBRA_GA] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GA_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                  SUBSET; FORALL_IN_IMAGE; IN_HOPF_POINTS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:((1->num)->A)->D` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV];
    MAP_EVERY X_GEN_TAC [`p:((1->num)->A)->D`; `q:((1->num)->A)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_PRIMITIVE THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; RING_HOMOMORPHISM_POLY_CONST];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_HOPF_POINTS] THEN X_GEN_TAC `a:D` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:((1->num)->A)->D` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_REWRITE_TAC[POLY_VAR_UNIV];
      DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (ring_carrier(poly_ring r (:1)))
                   (poly_extend (r,w) (u:A->D) (\v:1. a))` THEN
      ASM_SIMP_TAC[RESTRICTION; POLY_VAR_UNIV; POLY_EXTEND_VAR;
                   RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:((1->num)->A)->D`; `q:((1->num)->A)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(poly_ring (r:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:D ring`;
                          `poly_const (r:A ring):A->(1->num)->A`; `u:A->D`;
                          `{poly_var (r:A ring) one}`] THEN
    ASM_REWRITE_TAC[IN_SING] THEN CONJ_TAC THENL
     [REWRITE_TAC[SET_RULE
                  `IMAGE (f:A->B) s UNION {a} = a INSERT IMAGE f s`] THEN
      REWRITE_TAC[POLY_SUBRING_GENERATED_1];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The multiplicative group G_m (Waterhouse 1.4, 2.2). Its ring k[X,1/X] is  *)
(* presented as gm_ring r = r[x,y]/(xy - 1), x = gm_var r T and              *)
(* y = gm_var r F, with x and y grouplike, e x = e y = 1, i x = y and        *)
(* i y = x. Its points in w form the unit group of w (GM_POINT_GROUP, with   *)
(* unit_group of Library/ring_groups.ml).                                    *)
(* ------------------------------------------------------------------------- *)

let gm_relation = new_definition
 `gm_relation (r:A ring) =
        ring_sub (poly_ring r (:bool))
          (ring_mul (poly_ring r (:bool)) (poly_var r T) (poly_var r F))
          (ring_1 (poly_ring r (:bool)))`;;

let GM_RELATION_IN_CARRIER = prove
 (`!r:A ring. gm_relation r IN ring_carrier(poly_ring r (:bool))`,
  SIMP_TAC[gm_relation; RING_SUB; RING_MUL; RING_1; POLY_VAR_UNIV]);;

let GM_RELATION = prove
 (`!r w (u:A->D) x.
        ring_homomorphism(r,w) u /\
        x T IN ring_carrier w /\ x F IN ring_carrier w
        ==> gm_relation r IN ring_carrier(poly_ring r (:bool)) /\
            poly_extend (r,w) u x (gm_relation r) =
            ring_sub w (ring_mul w (x T) (x F)) (ring_1 w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b. (x:bool->D) b IN ring_carrier w` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_BOOL_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:bool)`; `u:A->D`; `x:bool->D`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[gm_relation] THEN
  SIMP_TAC[RING_SUB; RING_MUL; RING_1; POLY_VAR_UNIV] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                                     MATCH_MP RING_HOMOMORPHISM_MUL th;
                                     MATCH_MP RING_HOMOMORPHISM_1 th;
                                     RING_MUL; RING_1; POLY_VAR_UNIV;
                                     POLY_EXTEND_VAR]));;

let gm_ring = new_definition
 `gm_ring (r:A ring) = poly_quotient r (:bool) {gm_relation r}`;;

let gm_const = new_definition
 `gm_const (r:A ring) = poly_quotient_const r (:bool) {gm_relation r}`;;

let gm_var = new_definition
 `gm_var (r:A ring) = poly_quotient_var r (:bool) {gm_relation r}`;;

let GM_RING = prove
 (`!r:A ring.
        ring_homomorphism(r,gm_ring r) (gm_const r) /\
        (!b. gm_var r b IN ring_carrier(gm_ring r)) /\
        ring_mul (gm_ring r) (gm_var r T) (gm_var r F) = ring_1 (gm_ring r) /\
        ring_carrier(subring_generated (gm_ring r)
          (IMAGE (gm_const r) (ring_carrier r) UNION
           {gm_var r T,gm_var r F})) =
        ring_carrier(gm_ring r)`,
  GEN_TAC THEN REWRITE_TAC[gm_ring; gm_const; gm_var] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:bool)`; `{gm_relation (r:A ring)}`]
         POLY_QUOTIENT) THEN
  REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:bool)`; `{gm_relation (r:A ring)}`;
                   `gm_relation (r:A ring)`] POLY_QUOTIENT_RELATION) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `poly_quotient (r:A ring) (:bool) {gm_relation r}`;
                   `poly_quotient_const (r:A ring) (:bool) {gm_relation r}`;
                   `poly_quotient_var (r:A ring) (:bool) {gm_relation r}`]
           GM_RELATION) THEN
    ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_1];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    SMT_TAC[]]);;

let gm_comul = new_definition
 `gm_comul (r:A ring) =
        poly_quotient_lift
          (r,tensor_ring (r,gm_ring r,gm_ring r) (gm_const r,gm_const r))
          (:bool) {gm_relation r}
         (tensor_ring_inl (r,gm_ring r,gm_ring r)
          (gm_const r,gm_const r) o gm_const r)
         (\b. ring_mul (tensor_ring (r,gm_ring r,gm_ring r)
                        (gm_const r,gm_const r))
                (tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                 (gm_var r b))
                (tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                 (gm_var r b)))`;;

let gm_counit = new_definition
 `gm_counit (r:A ring) =
        poly_quotient_lift (r,r) (:bool) {gm_relation r} (\x. x)
                           (\b. ring_1 r)`;;

let gm_antipode = new_definition
 `gm_antipode (r:A ring) =
        poly_quotient_lift (r,gm_ring r) (:bool) {gm_relation r} (gm_const r)
                           (\b. gm_var r (~b))`;;

let GM_HOPF_MAPS = prove
 (`!r:A ring.
        algebra_homomorphism
         (r,gm_ring r,tensor_ring (r,gm_ring r,gm_ring r)
          (gm_const r,gm_const r))
         (gm_const r,
          tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const r) o
          gm_const r)
         (gm_comul r) /\
        algebra_homomorphism (r,gm_ring r,r) (gm_const r,(\x. x))
                             (gm_counit r) /\
        algebra_homomorphism (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                             (gm_antipode r) /\
        (!b. gm_comul r (gm_var r b) =
             ring_mul (tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const r))
              (tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                               (gm_var r b))
              (tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                               (gm_var r b))) /\
        (!b. gm_counit r (gm_var r b) = ring_1 r) /\
        (!b. gm_antipode r (gm_var r b) = gm_var r (~b))`,
  GEN_TAC THEN MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(gm_ring r,tensor_ring (r,gm_ring r,gm_ring r)
                      (gm_const r,gm_const (r:A ring)))
    (tensor_ring_inl (r,gm_ring r,gm_ring r)
     (gm_const r,gm_const (r:A ring))) /\
    ring_homomorphism(gm_ring r,tensor_ring (r,gm_ring r,gm_ring r)
                      (gm_const r,gm_const (r:A ring)))
      (tensor_ring_inr (r,gm_ring r,gm_ring r)
       (gm_const r,gm_const (r:A ring))) /\
    ring_homomorphism(r,tensor_ring (r,gm_ring r,gm_ring r)
                      (gm_const r,gm_const (r:A ring)))
      (tensor_ring_inl (r,gm_ring r,gm_ring r)
       (gm_const r,gm_const (r:A ring)) o gm_const r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `gm_ring (r:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
    (gm_var r b) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                 (gm_const r,gm_const (r:A ring))) /\
        tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
          (gm_var r b) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                       (gm_const r,gm_const (r:A ring)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gm_ring (r:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `tensor_ring (r,gm_ring r,gm_ring r)
                  (gm_const r,gm_const (r:A ring))`; `(:bool)`;
                 `{gm_relation (r:A ring)}`;
                 `tensor_ring_inl (r,gm_ring r,gm_ring r)
                  (gm_const r,gm_const (r:A ring)) o gm_const r`;
                 `\b. ring_mul (tensor_ring (r,gm_ring r,gm_ring r)
                                (gm_const r,gm_const (r:A ring)))
                        (tensor_ring_inl (r,gm_ring r,gm_ring r)
                         (gm_const r,gm_const (r:A ring)) (gm_var r b))
                        (tensor_ring_inr (r,gm_ring r,gm_ring r)
                         (gm_const r,gm_const (r:A ring)) (gm_var r b))`]
         POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `(:bool)`; `{gm_relation (r:A ring)}`;
                 `\x:A. x`; `\b:bool. ring_1 (r:A ring)`]
         POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `(:bool)`;
                 `{gm_relation (r:A ring)}`; `gm_const (r:A ring)`;
                 `\b. gm_var (r:A ring) (~b)`] POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM gm_ring; GSYM gm_const; GSYM gm_var; GSYM gm_comul;
              GSYM gm_counit; GSYM gm_antipode; IN_UNIV; SING_SUBSET] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RING_1; RING_MUL; GM_RELATION;
               GM_RELATION_IN_CARRIER] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`gm_ring (r:A ring)`; `gm_var (r:A ring) F`;
                   `gm_var (r:A ring) T`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
    STRIP_TAC] THEN
  ANTS_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1; RING_SUB_REFL]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_MUL_INL_INR_MUL] THEN
    ASSUM_LIST(fun thl ->
      SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_1) thl)) THEN
    SIMP_TAC[RING_MUL_LID; RING_1; RING_SUB_REFL];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

let HOPF_ALGEBRA_GM = prove
 (`!r:A ring.
        hopf_algebra (r,gm_ring r) (gm_const r)
                     (gm_comul r,gm_counit r,gm_antipode r)`,
  GEN_TAC THEN MATCH_MP_TAC HOPF_ALGEBRA_GENERATORS THEN
  EXISTS_TAC `{gm_var (r:A ring) T,gm_var r F}` THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `gm_ring (r:A ring)`;
                 `gm_ring (r:A ring)`; `gm_const (r:A ring)`;
                 `gm_const (r:A ring)`; `gm_const (r:A ring)`]
         TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
      (gm_const (r:A ring) o gm_counit r) /\
    algebra_homomorphism (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
      (\x:(((bool->num)->A)->bool). x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_GROUPLIKE; HOPF_CONV; o_THM] THEN
  SUBGOAL_THEN
   `ring_mul (gm_ring r) (gm_var r F) (gm_var r T) = ring_1
    (gm_ring (r:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gm_ring (r:A ring)`; `gm_var (r:A ring) F`;
                   `gm_var (r:A ring) T`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. tensor_ring3_inj1 (r,gm_ring r,gm_ring r,gm_ring r)
    (gm_const r,gm_const r,gm_const (r:A ring)) (gm_var r b) IN
    ring_carrier(tensor_ring3 (r,gm_ring r,gm_ring r,gm_ring r)
                 (gm_const r,gm_const r,gm_const (r:A ring))) /\
        tensor_ring3_inj2 (r,gm_ring r,gm_ring r,gm_ring r)
          (gm_const r,gm_const r,gm_const (r:A ring)) (gm_var r b) IN
          ring_carrier(tensor_ring3 (r,gm_ring r,gm_ring r,gm_ring r)
                       (gm_const r,gm_const r,gm_const (r:A ring))) /\
        tensor_ring3_inj3 (r,gm_ring r,gm_ring r,gm_ring r)
          (gm_const r,gm_const r,gm_const (r:A ring)) (gm_var r b) IN
          ring_carrier(tensor_ring3 (r,gm_ring r,gm_ring r,gm_ring r)
                       (gm_const r,gm_const r,gm_const (r:A ring)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gm_ring (r:A ring)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
               (CONJUNCT1(SPEC `r:A ring` GM_RING));
               RING_MUL_LID; RING_MUL_RID; RING_MUL_ASSOC; RING_MUL]);;

let GM_POINT_GROUP = prove
 (`!r w (u:A->D).
        ring_homomorphism(r,w) u
        ==> group_isomorphism
             (hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                               (gm_comul r,gm_counit r,gm_antipode r),
              unit_group w)
             (\p. p(gm_var r T))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `w:D ring`;
                 `gm_const (r:A ring)`; `u:A->D`; `gm_comul (r:A ring)`;
                 `gm_counit (r:A ring)`; `gm_antipode (r:A ring)`]
         HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[HOPF_ALGEBRA_GM] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. algebra_homomorphism (r,gm_ring r,w) (gm_const r,u) p
        ==> (p:(((bool->num)->A)->bool)->D) (gm_var r T) IN ring_carrier w /\
            p(gm_var r F) IN ring_carrier w /\
            ring_mul w (p(gm_var r T)) (p(gm_var r F)) = ring_1 w`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `gm_ring (r:A ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `gm_ring (r:A ring)` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
        MP_TAC(SPECL [`gm_var (r:A ring) T`; `gm_var (r:A ring) F`]
                     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
                  FORALL_IN_IMAGE; IN_HOPF_POINTS; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(((bool->num)->A)->bool)->D` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(((bool->num)->A)->bool)->D`) THEN
    ASM_REWRITE_TAC[ring_unit] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(((bool->num)->A)->bool)->D`;
                         `q:(((bool->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_GROUPLIKE THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_HOPF_POINTS; IN_ELIM_THM] THEN
    X_GEN_TAC `a:D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:(((bool->num)->A)->bool)->D`
        STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:(((bool->num)->A)->bool)->D`) THEN
      ASM_REWRITE_TAC[ring_unit] THEN MESON_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:bool)`;
                     `{gm_relation (r:A ring)}`; `u:A->D`;
                     `\b. if b then a else ring_inv w (a:D)`]
             POLY_QUOTIENT_LIFT) THEN
      REWRITE_TAC[GSYM gm_ring; GSYM gm_const; GSYM gm_var; IN_UNIV;
                  SING_SUBSET; GM_RELATION_IN_CARRIER; IN_SING;
                  FORALL_UNWIND_THM2] THEN
      ASM_SIMP_TAC[GM_RELATION; RING_INV; RING_UNIT_IN_CARRIER; COND_ID] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [GEN_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
          ASM_SIMP_TAC[RING_MUL_RINV; RING_SUB_REFL; RING_1]];
        STRIP_TAC] THEN
      EXISTS_TAC `RESTRICTION (ring_carrier(gm_ring r))
                   (poly_quotient_lift (r,w) (:bool) {gm_relation r} (u:A->D)
                      (\b. if b then a else ring_inv w (a:D)))` THEN
      ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL;
                   ALGEBRA_HOMOMORPHISM_RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`p:(((bool->num)->A)->bool)->D`;
                         `q:(((bool->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(gm_ring (r:A ring))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:D ring`; `gm_const (r:A ring)`;
                          `u:A->D`; `{gm_var (r:A ring) T,gm_var r F}`] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY;
                    IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `p:(((bool->num)->A)->bool)->D` th) THEN
      MP_TAC(SPEC `q:(((bool->num)->A)->bool)->D` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_RINV_UNIQUE]]);;

(* ------------------------------------------------------------------------- *)
(* The n-th roots of unity mu_n (Waterhouse 2.1):                            *)
(* mu_ring r n = r[x]/(x^n - 1) with x = mu_var r n grouplike, e x = 1 and   *)
(* i x = x^(n-1), for n > 0. Its points in w form the group of n-th roots of *)
(* unity in w, a subgroup of the units (MU_POINT_GROUP).                     *)
(* ------------------------------------------------------------------------- *)

let mu_relation = new_definition
 `mu_relation (r:A ring) n =
        ring_sub (poly_ring r (:1))
          (ring_pow (poly_ring r (:1)) (poly_var r one) n)
          (ring_1 (poly_ring r (:1)))`;;

let MU_RELATION_IN_CARRIER = prove
 (`!(r:A ring) n. mu_relation r n IN ring_carrier(poly_ring r (:1))`,
  SIMP_TAC[mu_relation; RING_SUB; RING_POW; RING_1; POLY_VAR_UNIV]);;

let MU_RELATION = prove
 (`!r w (u:A->D) x n.
        ring_homomorphism(r,w) u /\ x one IN ring_carrier w
        ==> poly_extend (r,w) u x (mu_relation r n) =
            ring_sub w (ring_pow w (x one) n) (ring_1 w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. (x:1->D) i IN ring_carrier w` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_ONE_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:1)`; `u:A->D`; `x:1->D`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[mu_relation] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                                     MATCH_MP RING_HOMOMORPHISM_POW th;
                                     MATCH_MP RING_HOMOMORPHISM_1 th;
                                     RING_POW; RING_1; POLY_VAR_UNIV;
                                     POLY_EXTEND_VAR]));;

let mu_ring = new_definition
 `mu_ring (r:A ring) n = poly_quotient r (:1) {mu_relation r n}`;;

let mu_const = new_definition
 `mu_const (r:A ring) n = poly_quotient_const r (:1) {mu_relation r n}`;;

let mu_var = new_definition
 `mu_var (r:A ring) n = poly_quotient_var r (:1) {mu_relation r n} one`;;

let MU_RING = prove
 (`!(r:A ring) n.
        ring_homomorphism(r,mu_ring r n) (mu_const r n) /\
        mu_var r n IN ring_carrier(mu_ring r n) /\
        ring_pow (mu_ring r n) (mu_var r n) n = ring_1 (mu_ring r n) /\
        ring_carrier(subring_generated (mu_ring r n)
          (IMAGE (mu_const r n) (ring_carrier r) UNION {mu_var r n})) =
        ring_carrier(mu_ring r n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mu_ring; mu_const; mu_var] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{mu_relation (r:A ring) n}`]
         POLY_QUOTIENT) THEN
  REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{mu_relation (r:A ring) n}`;
                   `mu_relation (r:A ring) n`] POLY_QUOTIENT_RELATION) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `poly_quotient (r:A ring) (:1) {mu_relation r n}`;
                   `poly_quotient_const (r:A ring) (:1) {mu_relation r n}`;
                   `poly_quotient_var (r:A ring) (:1) {mu_relation r n}`;
                   `n:num`] MU_RELATION) THEN
    ASM_REWRITE_TAC[IN_SING; MU_RELATION_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[UNIV_1; IMAGE_CLAUSES]]);;

let mu_comul = new_definition
 `mu_comul (r:A ring) n =
        poly_quotient_lift
          (r,tensor_ring (r,mu_ring r n,mu_ring r n)
           (mu_const r n,mu_const r n)) (:1) {mu_relation r n}
         (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
          (mu_const r n,mu_const r n) o mu_const r n)
         (\v. ring_mul (tensor_ring (r,mu_ring r n,mu_ring r n)
                        (mu_const r n,mu_const r n))
                (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
                 (mu_const r n,mu_const r n) (mu_var r n))
                (tensor_ring_inr (r,mu_ring r n,mu_ring r n)
                 (mu_const r n,mu_const r n) (mu_var r n)))`;;

let mu_counit = new_definition
 `mu_counit (r:A ring) n =
        poly_quotient_lift (r,r) (:1) {mu_relation r n} (\x. x)
                           (\v. ring_1 r)`;;

let mu_antipode = new_definition
 `mu_antipode (r:A ring) n =
        poly_quotient_lift (r,mu_ring r n) (:1) {mu_relation r n} (mu_const r n)
                           (\v. ring_pow (mu_ring r n) (mu_var r n) (n - 1))`;;

let MU_HOPF_MAPS = prove
 (`!(r:A ring) n.
        algebra_homomorphism
          (r,mu_ring r n,tensor_ring (r,mu_ring r n,mu_ring r n)
           (mu_const r n,mu_const (r:A ring) n))
          (mu_const r n,tensor_ring_inl (r,mu_ring r n,mu_ring r n)
           (mu_const r n,mu_const (r:A ring) n) o mu_const r n)
         (mu_comul r n) /\
        algebra_homomorphism (r,mu_ring r n,r) (mu_const r n,(\x. x))
                             (mu_counit r n) /\
        algebra_homomorphism (r,mu_ring r n,mu_ring r n)
                             (mu_const r n,mu_const r n) (mu_antipode r n) /\
        mu_comul r n (mu_var r n) =
        ring_mul (tensor_ring (r,mu_ring r n,mu_ring r n)
                  (mu_const r n,mu_const (r:A ring) n))
          (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
           (mu_const r n,mu_const (r:A ring) n) (mu_var r n))
          (tensor_ring_inr (r,mu_ring r n,mu_ring r n)
           (mu_const r n,mu_const (r:A ring) n) (mu_var r n)) /\
        mu_counit r n (mu_var r n) = ring_1 r /\
        mu_antipode r n (mu_var r n) =
        ring_pow (mu_ring r n) (mu_var r n) (n - 1)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(mu_ring r n,tensor_ring (r,mu_ring r n,mu_ring r n)
                      (mu_const r n,mu_const (r:A ring) n))
    (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
     (mu_const r n,mu_const (r:A ring) n)) /\
    ring_homomorphism(mu_ring r n,tensor_ring (r,mu_ring r n,mu_ring r n)
                      (mu_const r n,mu_const (r:A ring) n))
      (tensor_ring_inr (r,mu_ring r n,mu_ring r n)
       (mu_const r n,mu_const (r:A ring) n)) /\
    ring_homomorphism(r,tensor_ring (r,mu_ring r n,mu_ring r n)
                      (mu_const r n,mu_const (r:A ring) n))
      (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
       (mu_const r n,mu_const (r:A ring) n) o mu_const r n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `mu_ring (r:A ring) n` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,mu_ring r n,mu_ring r n)
    (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
    ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                 (mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring_inr (r,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
      ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                   (mu_const r n,mu_const (r:A ring) n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `mu_ring (r:A ring) n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `tensor_ring (r,mu_ring r n,mu_ring r n)
                  (mu_const r n,mu_const (r:A ring) n)`; `(:1)`;
                 `{mu_relation (r:A ring) n}`;
                 `tensor_ring_inl (r,mu_ring r n,mu_ring r n)
                  (mu_const r n,mu_const (r:A ring) n) o mu_const r n`;
                 `\v:1. ring_mul (tensor_ring (r,mu_ring r n,mu_ring r n)
                                  (mu_const r n,mu_const (r:A ring) n))
                  (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
                   (mu_const r n,mu_const (r:A ring) n) (mu_var r n))
                                   (tensor_ring_inr (r,mu_ring r n,mu_ring r n)
                                    (mu_const r n,mu_const (r:A ring) n)
                                    (mu_var r n))`]
         POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `(:1)`; `{mu_relation (r:A ring) n}`;
                 `\x:A. x`; `\v:1. ring_1 (r:A ring)`] POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `(:1)`;
                 `{mu_relation (r:A ring) n}`; `mu_const (r:A ring) n`;
                 `\v:1. ring_pow (mu_ring r n) (mu_var (r:A ring) n) (n - 1)`]
         POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM mu_ring; GSYM mu_const; GSYM mu_comul; GSYM mu_counit;
              GSYM mu_antipode; IN_UNIV; SING_SUBSET; IN_SING;
              FORALL_UNWIND_THM2; MU_RELATION_IN_CARRIER] THEN
  REWRITE_TAC[GSYM mu_var] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RING_1; RING_MUL; RING_POW;
               MU_RELATION] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE; RING_SUB_REFL; RING_1];
    STRIP_TAC] THEN
  ANTS_TAC THENL [SIMP_TAC[RING_POW_ONE; RING_1; RING_SUB_REFL]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW] THEN
    ASSUM_LIST(fun thl ->
      ASM_SIMP_TAC(map GSYM
                   (mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl))) THEN
    ASM_REWRITE_TAC[] THEN
    ASSUM_LIST(fun thl ->
      SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_1) thl)) THEN
    SIMP_TAC[RING_MUL_LID; RING_1; RING_SUB_REFL];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[mu_var]);;

let MU_POW_PRED = prove
 (`!r (x:A) n.
        ~(n = 0) /\ x IN ring_carrier r /\ ring_pow r x n = ring_1 r
        ==> ring_mul r (ring_pow r x (n - 1)) x = ring_1 r /\
            ring_mul r x (ring_pow r x (n - 1)) = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r (ring_pow r x (n - 1)) (x:A) = ring_1 r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `x:A`; `n - 1`; `1`] RING_POW_ADD) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `n - 1 + 1 = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_pow r (x:A) (n - 1)`]
         RING_MUL_SYM) THEN
  ASM_SIMP_TAC[RING_POW]);;

let HOPF_ALGEBRA_MU = prove
 (`!(r:A ring) n.
        ~(n = 0)
        ==> hopf_algebra (r,mu_ring r n) (mu_const r n)
                         (mu_comul r n,mu_counit r n,mu_antipode r n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ALGEBRA_GENERATORS THEN
  EXISTS_TAC `{mu_var (r:A ring) n}` THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SING_SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `mu_ring (r:A ring) n`;
                 `mu_ring (r:A ring) n`; `mu_const (r:A ring) n`;
                 `mu_const (r:A ring) n`; `mu_const (r:A ring) n`]
         TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,mu_ring r n,mu_ring r n) (mu_const r n,mu_const r n)
      (mu_const (r:A ring) n o mu_counit r n) /\
    algebra_homomorphism (r,mu_ring r n,mu_ring r n) (mu_const r n,mu_const r n)
      (\x:((1->num)->A)->bool. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_GROUPLIKE; HOPF_CONV; o_THM] THEN
  SUBGOAL_THEN
   `tensor_ring3_inj1 (r,mu_ring r n,mu_ring r n,mu_ring r n)
    (mu_const r n,mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
    ring_carrier(tensor_ring3 (r,mu_ring r n,mu_ring r n,mu_ring r n)
                 (mu_const r n,mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring3_inj2 (r,mu_ring r n,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
      ring_carrier(tensor_ring3 (r,mu_ring r n,mu_ring r n,mu_ring r n)
                   (mu_const r n,mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring3_inj3 (r,mu_ring r n,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
      ring_carrier(tensor_ring3 (r,mu_ring r n,mu_ring r n,mu_ring r n)
                   (mu_const r n,mu_const r n,mu_const (r:A ring) n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `mu_ring (r:A ring) n` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
                (CONJUNCT1(SPECL [`r:A ring`; `n:num`] MU_RING));
               RING_MUL_LID; RING_MUL_RID; RING_MUL_ASSOC; RING_MUL;
               MU_POW_PRED]);;

let RING_ROOTS_OF_UNITY_SUBGROUP = prove
 (`!(r:A ring) n.
        ~(n = 0)
        ==> {x | x IN ring_carrier r /\ ring_pow r x n = ring_1 r} subgroup_of
            unit_group r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_1; RING_POW_ONE; RING_INV; RING_MUL; RING_MUL_POW;
           RING_POW_INV; RING_INV_1; RING_MUL_LID] THEN
  REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[MU_POW_PRED; RING_POW]);;

let MU_POINT_GROUP = prove
 (`!r w (u:A->D) n.
        ring_homomorphism(r,w) u /\ ~(n = 0)
        ==> group_isomorphism
             (hopf_point_group (r,mu_ring r n,w) (mu_const r n,u)
                               (mu_comul r n,mu_counit r n,mu_antipode r n),
              subgroup_generated (unit_group w)
               {x | x IN ring_carrier w /\ ring_pow w x n = ring_1 w})
             (\p. p(mu_var r n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `w:D ring`;
                 `mu_const (r:A ring) n`; `u:A->D`; `mu_comul (r:A ring) n`;
                 `mu_counit (r:A ring) n`; `mu_antipode (r:A ring) n`]
         HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_MU] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_HOPF_MAPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. algebra_homomorphism (r,mu_ring r n,w) (mu_const r n,u) p
        ==> (p:(((1->num)->A)->bool)->D) (mu_var r n) IN ring_carrier w /\
            ring_pow w (p(mu_var r n)) n = ring_1 w`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `mu_ring (r:A ring) n` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
        MP_TAC(SPECL [`mu_var (r:A ring) n`; `n:num`]
                     (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
               FORALL_IN_IMAGE; IN_HOPF_POINTS; CONJUNCT2 SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RING_ROOTS_OF_UNITY_SUBGROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(((1->num)->A)->bool)->D` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(((1->num)->A)->bool)->D`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(((1->num)->A)->bool)->D`;
                         `q:(((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_GROUPLIKE THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_HOPF_POINTS; IN_ELIM_THM] THEN
    X_GEN_TAC `a:D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:(((1->num)->A)->bool)->D`
        STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:(((1->num)->A)->bool)->D`) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:1)`;
                     `{mu_relation (r:A ring) n}`; `u:A->D`; `\v:1. (a:D)`]
             POLY_QUOTIENT_LIFT) THEN
      REWRITE_TAC[GSYM mu_ring; GSYM mu_const; IN_UNIV; SING_SUBSET;
                  MU_RELATION_IN_CARRIER; IN_SING; FORALL_UNWIND_THM2] THEN
      ASM_SIMP_TAC[MU_RELATION; RING_SUB_REFL; RING_1] THEN STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION (ring_carrier(mu_ring r n))
                   (poly_quotient_lift (r,w) (:1) {mu_relation r n} (u:A->D)
                      (\v:1. (a:D)))` THEN
      ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL;
                   ALGEBRA_HOMOMORPHISM_RESTRICTION] THEN
      ASM_REWRITE_TAC[mu_var]];
    MAP_EVERY X_GEN_TAC [`p:(((1->num)->A)->bool)->D`;
                         `q:(((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(mu_ring (r:A ring) n)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:D ring`; `mu_const (r:A ring) n`;
                          `u:A->D`; `{mu_var (r:A ring) n}`] THEN
    ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The group alpha_p (Waterhouse 2.1), for p prime with p = 0 in r:          *)
(* alpha_ring r p = r[x]/(x^p) with x = alpha_var r p primitive, e x = 0 and *)
(* i x = -x. The comultiplication is well defined by the freshman's dream    *)
(* (x + y)^p = x^p + y^p, here in any ring with p = 0 (RING_FRESHMAN_PRIME   *)
(* of modules.ml; RING_BINOMIAL_FRESHMAN assumes prime(ring_char r), which   *)
(* fails for the trivial ring). Its points in w form the additive group of   *)
(* the x with x^p = 0 (ALPHA_POINT_GROUP).                                   *)
(* ------------------------------------------------------------------------- *)

let alpha_relation = new_definition
 `alpha_relation (r:A ring) p =
        ring_pow (poly_ring r (:1)) (poly_var r one) p`;;

let ALPHA_RELATION_IN_CARRIER = prove
 (`!(r:A ring) p. alpha_relation r p IN ring_carrier(poly_ring r (:1))`,
  SIMP_TAC[alpha_relation; RING_POW; POLY_VAR_UNIV]);;

let ALPHA_RELATION = prove
 (`!r w (u:A->D) x p.
        ring_homomorphism(r,w) u /\ x one IN ring_carrier w
        ==> poly_extend (r,w) u x (alpha_relation r p) = ring_pow w (x one) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. (x:1->D) i IN ring_carrier w` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_ONE_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:1)`; `u:A->D`; `x:1->D`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[alpha_relation] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                     MATCH_MP RING_HOMOMORPHISM_1 th;
                                     RING_POW; RING_1; POLY_VAR_UNIV;
                                     POLY_EXTEND_VAR]));;

let alpha_ring = new_definition
 `alpha_ring (r:A ring) p = poly_quotient r (:1) {alpha_relation r p}`;;

let alpha_const = new_definition
 `alpha_const (r:A ring) p = poly_quotient_const r (:1) {alpha_relation r p}`;;

let alpha_var = new_definition
 `alpha_var (r:A ring) p = poly_quotient_var r (:1) {alpha_relation r p} one`;;

let ALPHA_RING = prove
 (`!(r:A ring) p.
        ring_homomorphism(r,alpha_ring r p) (alpha_const r p) /\
        alpha_var r p IN ring_carrier(alpha_ring r p) /\
        ring_pow (alpha_ring r p) (alpha_var r p) p = ring_0 (alpha_ring r p) /\
        ring_carrier(subring_generated (alpha_ring r p)
          (IMAGE (alpha_const r p) (ring_carrier r) UNION {alpha_var r p})) =
        ring_carrier(alpha_ring r p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[alpha_ring; alpha_const; alpha_var] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{alpha_relation (r:A ring) p}`]
         POLY_QUOTIENT) THEN
  REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{alpha_relation (r:A ring) p}`;
                   `alpha_relation (r:A ring) p`] POLY_QUOTIENT_RELATION) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `poly_quotient (r:A ring) (:1) {alpha_relation r p}`;
                   `poly_quotient_const (r:A ring) (:1) {alpha_relation r p}`;
                   `poly_quotient_var (r:A ring) (:1) {alpha_relation r p}`;
                   `p:num`] ALPHA_RELATION) THEN
    ASM_REWRITE_TAC[IN_SING; ALPHA_RELATION_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[UNIV_1; IMAGE_CLAUSES]]);;

let alpha_comul = new_definition
 `alpha_comul (r:A ring) p =
        poly_quotient_lift
          (r,tensor_ring (r,alpha_ring r p,alpha_ring r p)
           (alpha_const r p,alpha_const (r:A ring) p)) (:1) {alpha_relation r p}
         (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
          (alpha_const r p,alpha_const (r:A ring) p) o alpha_const r p)
         (\v. ring_add (tensor_ring (r,alpha_ring r p,alpha_ring r p)
                        (alpha_const r p,alpha_const (r:A ring) p))
          (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
           (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p))
          (tensor_ring_inr (r,alpha_ring r p,alpha_ring r p)
           (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p)))`;;

let alpha_counit = new_definition
 `alpha_counit (r:A ring) p =
        poly_quotient_lift (r,r) (:1) {alpha_relation r p} (\x. x)
                           (\v. ring_0 r)`;;

let alpha_antipode = new_definition
 `alpha_antipode (r:A ring) p =
        poly_quotient_lift (r,alpha_ring r p) (:1) {alpha_relation r p}
                           (alpha_const r p)
                           (\v. ring_neg (alpha_ring r p) (alpha_var r p))`;;

let ALPHA_HOPF_MAPS = prove
 (`!(r:A ring) p.
        prime p /\ ring_of_num r p = ring_0 r
        ==> algebra_homomorphism
          (r,alpha_ring r p,tensor_ring (r,alpha_ring r p,alpha_ring r p)
           (alpha_const r p,alpha_const (r:A ring) p))
              (alpha_const r p,tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
               (alpha_const r p,alpha_const (r:A ring) p) o alpha_const r p)
                (alpha_comul r p) /\
            algebra_homomorphism (r,alpha_ring r p,r) (alpha_const r p,(\x. x))
                                 (alpha_counit r p) /\
            algebra_homomorphism (r,alpha_ring r p,alpha_ring r p)
              (alpha_const r p,alpha_const r p) (alpha_antipode r p) /\
            alpha_comul r p (alpha_var r p) =
            ring_add (tensor_ring (r,alpha_ring r p,alpha_ring r p)
                      (alpha_const r p,alpha_const (r:A ring) p))
              (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
               (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p))
              (tensor_ring_inr (r,alpha_ring r p,alpha_ring r p)
               (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p)) /\
            alpha_counit r p (alpha_var r p) = ring_0 r /\
            alpha_antipode r p (alpha_var r p) =
            ring_neg (alpha_ring r p) (alpha_var r p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_RING) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(alpha_ring r p,tensor_ring
                      (r,alpha_ring r p,alpha_ring r p)
                      (alpha_const r p,alpha_const (r:A ring) p))
    (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
     (alpha_const r p,alpha_const (r:A ring) p)) /\
    ring_homomorphism(alpha_ring r p,tensor_ring
                      (r,alpha_ring r p,alpha_ring r p)
                      (alpha_const r p,alpha_const (r:A ring) p))
      (tensor_ring_inr (r,alpha_ring r p,alpha_ring r p)
       (alpha_const r p,alpha_const (r:A ring) p)) /\
    ring_homomorphism(r,tensor_ring (r,alpha_ring r p,alpha_ring r p)
                      (alpha_const r p,alpha_const (r:A ring) p))
      (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
       (alpha_const r p,alpha_const (r:A ring) p) o alpha_const r p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `alpha_ring (r:A ring) p` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
    (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p) IN
    ring_carrier(tensor_ring (r,alpha_ring r p,alpha_ring r p)
                 (alpha_const r p,alpha_const (r:A ring) p)) /\
    tensor_ring_inr (r,alpha_ring r p,alpha_ring r p)
      (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p) IN
      ring_carrier(tensor_ring (r,alpha_ring r p,alpha_ring r p)
                   (alpha_const r p,alpha_const (r:A ring) p)) /\
    ring_of_num (tensor_ring (r,alpha_ring r p,alpha_ring r p)
                 (alpha_const r p,alpha_const (r:A ring) p)) p = ring_0
      (tensor_ring (r,alpha_ring r p,alpha_ring r p)
       (alpha_const r p,alpha_const (r:A ring) p))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `alpha_ring (r:A ring) p` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `alpha_ring (r:A ring) p` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)] THEN
        ASSUME_TAC th) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `tensor_ring (r,alpha_ring r p,alpha_ring r p)
                  (alpha_const r p,alpha_const (r:A ring) p)`; `(:1)`;
                 `{alpha_relation (r:A ring) p}`;
                 `tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
                  (alpha_const r p,alpha_const (r:A ring) p) o alpha_const r p`;
                 `\v:1. ring_add (tensor_ring (r,alpha_ring r p,alpha_ring r p)
                                  (alpha_const r p,alpha_const (r:A ring) p))
                  (tensor_ring_inl (r,alpha_ring r p,alpha_ring r p)
                   (alpha_const r p,alpha_const (r:A ring) p) (alpha_var r p))
                                   (tensor_ring_inr
                                    (r,alpha_ring r p,alpha_ring r p)
                                    (alpha_const r p,alpha_const (r:A ring) p)
                                    (alpha_var r p))`]
         POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `(:1)`;
                 `{alpha_relation (r:A ring) p}`;
                 `\x:A. x`; `\v:1. ring_0 (r:A ring)`] POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `alpha_ring (r:A ring) p`; `(:1)`;
                 `{alpha_relation (r:A ring) p}`; `alpha_const (r:A ring) p`;
                 `\v:1. ring_neg (alpha_ring r p) (alpha_var (r:A ring) p)`]
         POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM alpha_ring; GSYM alpha_const; GSYM alpha_comul;
              GSYM alpha_counit; GSYM alpha_antipode; IN_UNIV; SING_SUBSET;
              IN_SING; FORALL_UNWIND_THM2; ALPHA_RELATION_IN_CARRIER] THEN
  REWRITE_TAC[GSYM alpha_var] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RING_0; RING_ADD; RING_NEG;
               ALPHA_RELATION] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_NEG; RING_NEG_0; COND_ID]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_FRESHMAN_PRIME] THEN
    ASSUM_LIST(fun thl ->
      ASM_SIMP_TAC(map GSYM
                   (mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl))) THEN
    ASM_REWRITE_TAC[] THEN
    ASSUM_LIST(fun thl ->
      SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0) thl)) THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[alpha_var]);;

let HOPF_ALGEBRA_ALPHA = prove
 (`!(r:A ring) p.
        prime p /\ ring_of_num r p = ring_0 r
        ==> hopf_algebra (r,alpha_ring r p) (alpha_const r p)
                         (alpha_comul r p,alpha_counit r p,alpha_antipode r p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ALGEBRA_GENERATORS THEN
  EXISTS_TAC `{alpha_var (r:A ring) p}` THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_HOPF_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SING_SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  MP_TAC(ISPECL [`r:A ring`; `alpha_ring (r:A ring) p`;
                 `alpha_ring (r:A ring) p`; `alpha_ring (r:A ring) p`;
                 `alpha_const (r:A ring) p`; `alpha_const (r:A ring) p`;
                 `alpha_const (r:A ring) p`] TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,alpha_ring r p,alpha_ring r p)
      (alpha_const r p,alpha_const r p)
      (alpha_const (r:A ring) p o alpha_counit r p) /\
    algebra_homomorphism (r,alpha_ring r p,alpha_ring r p)
      (alpha_const r p,alpha_const r p) (\x:((1->num)->A)->bool. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_PRIMITIVE; HOPF_CONV; o_THM] THEN
  SUBGOAL_THEN
   `tensor_ring3_inj1 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
    (alpha_const r p,alpha_const r p,alpha_const (r:A ring) p)
    (alpha_var r p) IN
    ring_carrier(tensor_ring3 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
                 (alpha_const r p,alpha_const r p,alpha_const (r:A ring) p)) /\
    tensor_ring3_inj2 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
      (alpha_const r p,alpha_const r p,alpha_const (r:A ring) p)
      (alpha_var r p) IN
      ring_carrier(tensor_ring3 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
                   (alpha_const r p,alpha_const r p,alpha_const
                    (r:A ring) p)) /\
    tensor_ring3_inj3 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
      (alpha_const r p,alpha_const r p,alpha_const (r:A ring) p)
      (alpha_var r p) IN
      ring_carrier(tensor_ring3 (r,alpha_ring r p,alpha_ring r p,alpha_ring r p)
                   (alpha_const r p,alpha_const r p,alpha_const (r:A ring) p))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `alpha_ring (r:A ring) p` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                (CONJUNCT1(SPECL [`r:A ring`; `p:num`] ALPHA_RING));
               RING_ADD_LZERO; RING_ADD_RZERO; RING_ADD_LNEG; RING_ADD_RNEG;
               RING_ADD_ASSOC; RING_ADD]);;

let ALPHA_POINT_GROUP = prove
 (`!r w (u:A->D) p.
        ring_homomorphism(r,w) u /\ prime p /\ ring_of_num r p = ring_0 r
        ==> group_isomorphism
             (hopf_point_group (r,alpha_ring r p,w) (alpha_const r p,u)
                               (alpha_comul r p,alpha_counit r p,
                                alpha_antipode r p),
              subgroup_generated (ring_additive_group w)
               {x | x IN ring_carrier w /\ ring_pow w x p = ring_0 w})
             (\f. f(alpha_var r p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `alpha_ring (r:A ring) p`; `w:D ring`;
                 `alpha_const (r:A ring) p`; `u:A->D`;
                 `alpha_comul (r:A ring) p`;
                 `alpha_counit (r:A ring) p`; `alpha_antipode (r:A ring) p`]
         HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_ALPHA] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_HOPF_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num w p = ring_0 (w:D ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`]
           RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. algebra_homomorphism (r,alpha_ring r p,w) (alpha_const r p,u) f
        ==> (f:(((1->num)->A)->bool)->D) (alpha_var r p) IN ring_carrier w /\
            ring_pow w (f(alpha_var r p)) p = ring_0 w`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `alpha_ring (r:A ring) p` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)] THEN
        MP_TAC(SPECL [`alpha_var (r:A ring) p`; `p:num`]
                     (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
               RING_ADDITIVE_GROUP; SUBSET;
               FORALL_IN_IMAGE; IN_HOPF_POINTS; CONJUNCT2 SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RING_NILPOTENT_SUBGROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:(((1->num)->A)->bool)->D` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:(((1->num)->A)->bool)->D`) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:(((1->num)->A)->bool)->D`;
                         `g:(((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_PRIMITIVE THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_HOPF_POINTS; IN_ELIM_THM] THEN
    X_GEN_TAC `a:D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->A)->bool)->D`
        STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:(((1->num)->A)->bool)->D`) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `(:1)`;
                     `{alpha_relation (r:A ring) p}`; `u:A->D`; `\v:1. (a:D)`]
             POLY_QUOTIENT_LIFT) THEN
      REWRITE_TAC[GSYM alpha_ring; GSYM alpha_const; IN_UNIV; SING_SUBSET;
                  ALPHA_RELATION_IN_CARRIER; IN_SING; FORALL_UNWIND_THM2] THEN
      ASM_SIMP_TAC[ALPHA_RELATION] THEN STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION (ring_carrier(alpha_ring r p))
                   (poly_quotient_lift (r,w) (:1) {alpha_relation r p} (u:A->D)
                      (\v:1. (a:D)))` THEN
      ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_EXTENSIONAL;
                   ALGEBRA_HOMOMORPHISM_RESTRICTION] THEN
      ASM_REWRITE_TAC[alpha_var]];
    MAP_EVERY X_GEN_TAC [`f:(((1->num)->A)->bool)->D`;
                         `g:(((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(alpha_ring (r:A ring) p)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `w:D ring`; `alpha_const (r:A ring) p`;
                          `u:A->D`; `{alpha_var (r:A ring) p}`] THEN
    ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cocommutative Hopf algebras (Waterhouse 1.4): hopf_cocommutative (r,s) h  *)
(* d says that swap o d = d, that is inr * inl = d at the generic pair of    *)
(* points of s (x) s. Then the convolution of points commutes                *)
(* (HOPF_COCOMMUTATIVE_POINTS) and every group of points is abelian          *)
(* (ABELIAN_HOPF_POINT_GROUP). The antipode reverses the comultiplication:   *)
(* d o i is the convolution (inr o i) * (inl o i), which is                  *)
(* (i (x) i) o swap o d (HOPF_ANTIPODE_COMUL), so d o i = (i (x) i) o d when *)
(* s is cocommutative (HOPF_ANTIPODE_COMUL_COCOMMUTATIVE).                   *)
(* ------------------------------------------------------------------------- *)

let hopf_cocommutative = new_definition
 `hopf_cocommutative (r:A ring,s:B ring) (h:A->B) (d:B->(B#B->A)->bool) <=>
        !x. x IN ring_carrier s
            ==> hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
                          (h,tensor_ring_inl (r,s,s) (h,h) o h) d
                          (tensor_ring_inr (r,s,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h)) x = d x`;;

let HOPF_COCOMMUTATIVE_POINTS = prove
 (`!r s w (h:A->B) (u:A->D) d e i p q.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,s,w) (h,u) q
        ==> hopf_conv (r,s,w) (h,u) d p q = hopf_conv (r,s,w) (h,u) d q p`,
  REWRITE_TAC[hopf_algebra; hopf_cocommutative] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `h:A->B`; `u:A->D`; `p:B->D`; `q:B->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier s:B->bool` THEN
  REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s,s) (h:A->B,h)`;
                 `w:D ring`; `h:A->B`; `tensor_ring_inl (r,s,s) (h:A->B,h) o h`;
                 `u:A->D`; `d:B->(B#B->A)->bool`;
                 `tensor_ring_inr (r,s,s) (h:A->B,h)`;
                 `tensor_ring_inl (r,s,s) (h:A->B,h)`;
                 `tensor_ring_lift (r,s,s,w) (h:A->B,h,u) (p:B->D,q)`;
                 `q:B->D`; `p:B->D`] HOPF_CONV_COMPOSE_EQ) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[HOPF_CONV_APPLY]);;

let ABELIAN_HOPF_POINT_GROUP = prove
 (`!r s w (h:A->B) (u:A->D) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u
        ==> abelian_group(hopf_point_group (r,s,w) (h,u) (d,e,i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
                   HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[abelian_group; IN_HOPF_POINTS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HOPF_COCOMMUTATIVE_POINTS THEN
  MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[]);;

let HOPF_ANTIPODE_COMUL = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ x IN ring_carrier s
        ==> d(i x) =
            hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
                      (h,tensor_ring_inl (r,s,s) (h,h) o h) d
                      (tensor_ring_inr (r,s,s) (h,h) o i)
                      (tensor_ring_inl (r,s,s) (h,h) o i) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> (d:B->(B#B->A)->bool) y IN
            ring_carrier(tensor_ring (r,s,s) (h:A->B,h)) /\
            (i:B->B) y IN ring_carrier s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`;
                 `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) (tensor_ring_inl (r,s,s) (h,h))
      IN hopf_points (r,s,tensor_ring (r,s,s) (h,h))
                     (h,tensor_ring_inl (r,s,s) (h,h) o h) /\
    RESTRICTION (ring_carrier s) (tensor_ring_inr (r,s,s) (h,h))
      IN hopf_points (r:A ring,s:B ring,tensor_ring (r,s,s) (h,h))
                     (h:A->B,tensor_ring_inl (r,s,s) (h,h) o h)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
              (h,tensor_ring_inl (r,s,s) (h,h) o h) d
              (RESTRICTION (ring_carrier s) (tensor_ring_inl (r,s,s) (h,h)))
              (RESTRICTION (ring_carrier s) (tensor_ring_inr (r,s,s) (h,h))) =
    RESTRICTION (ring_carrier s) (d:B->(B#B->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
    REWRITE_TAC[HOPF_CONV_EXTENSIONAL; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY; RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
      `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`;
      `RESTRICTION (ring_carrier s)
         (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h))`;
      `RESTRICTION (ring_carrier s)
         (tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h))`]
      TENSOR_RING_LIFT_EQ) THEN
    SIMP_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TENSOR_RING_LIFT_INJECTIONS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hopf_point_group (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d,e,i):(B->(B#B->A)->bool)group`;
    `RESTRICTION (ring_carrier s)
       (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h))`;
    `RESTRICTION (ring_carrier s)
       (tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h))`]
   GROUP_INV_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN AP_THM_TAC THEN
  MATCH_MP_TAC HOPF_CONV_EQ THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

let HOPF_ANTIPODE_COMUL_COCOMMUTATIVE = prove
 (`!r s (h:A->B) d e i x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        x IN ring_carrier s
        ==> d(i x) = tensor_ring_map (r,s,s,s,s) (h,h,h,h) (i,i) (d x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `x:B`] HOPF_ANTIPODE_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`;
                 `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h) o
                  (i:B->B)`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o
                  (i:B->B)`] HOPF_COCOMMUTATIVE_POINTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN
    CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_TENSOR_RING_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms of Hopf algebras (Waterhouse 1.4, 2.1): hopf_homomorphism   *)
(* (r,s,s') (h,h') (d,d') f says that f: s -> s' is an algebra map with      *)
(* d' o f = (f (x) f) o d on the carrier. Such an f induces a group          *)
(* homomorphism p |-> p o f from the points of s' in w to those of s,        *)
(* contravariantly (HOPF_HOMOMORPHISM_POINTS); being a group homomorphism,   *)
(* it also respects identities and inverses, so f preserves the counit and   *)
(* the antipode (HOPF_HOMOMORPHISM_COUNIT_ANTIPODE). For s cocommutative,    *)
(* the antipode of s is a Hopf algebra map (HOPF_HOMOMORPHISM_ANTIPODE), and *)
(* so is the convolution of two Hopf algebra maps out of s                   *)
(* (HOPF_HOMOMORPHISM_CONV). Composites of Hopf algebra maps are Hopf        *)
(* algebra maps (HOPF_HOMOMORPHISM_COMPOSE).                                 *)
(* ------------------------------------------------------------------------- *)

let hopf_homomorphism = new_definition
 `hopf_homomorphism (r:A ring,s:B ring,s':C ring) (h:A->B,h':A->C)
                    (d:B->(B#B->A)->bool,d':C->(C#C->A)->bool) (f:B->C) <=>
        algebra_homomorphism (r,s,s') (h,h') f /\
        !x. x IN ring_carrier s
            ==> d'(f x) =
                tensor_ring_map (r,s,s,s',s') (h,h,h',h') (f,f) (d x)`;;

let HOPF_HOMOMORPHISM_POINTS = prove
 (`!r s s' w (h:A->B) (h':A->C) (u:A->D) d e i d' e' i' f.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_algebra (r,s') h' (d',e',i') /\
        hopf_homomorphism (r,s,s') (h,h') (d,d') f /\
        ring_homomorphism(r,w) u
        ==> group_homomorphism
             (hopf_point_group (r,s',w) (h',u) (d',e',i'),
              hopf_point_group (r,s,w) (h,u) (d,e,i))
             (\p. RESTRICTION (ring_carrier s) (p o f))`,
  REWRITE_TAC[hopf_homomorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
                   HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `w:D ring`; `h':A->C`; `u:A->D`;
                 `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`]
         HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> concl th = `hopf_algebra (r,s) (h:A->B) (d,e,i)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> concl th =
           `hopf_algebra (r,s') (h':A->C) (d',e',i')`)) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s':C ring`; `h':A->C`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:C->D`; `q:C->D`] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier s:B->bool` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; HOPF_CONV_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:B->C) x IN ring_carrier s' /\
                (d:B->(B#B->A)->bool) x IN
                  ring_carrier(tensor_ring (r,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring`; EXISTS_TAC `s:B ring`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM; HOPF_CONV_APPLY; tensor_ring_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
                 `tensor_ring (r,s',s') (h':A->C,h')`; `w:D ring`;
                 `h:A->B`; `h:A->B`;
                 `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                 `u:A->D`; `tensor_ring_inl (r,s',s') (h':A->C,h') o (f:B->C)`;
                 `tensor_ring_inr (r,s',s') (h':A->C,h') o (f:B->C)`;
                 `tensor_ring_lift (r,s',s',w) (h':A->C,h',u:A->D) (p,q)`]
         TENSOR_RING_LIFT_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
        MAP_EVERY EXISTS_TAC [`s':C ring`; `h':A->C`]) THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR;
                 RING_HOMOMORPHISM_ALGEBRA_STRUCTURE] THEN
    MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `s':C ring`; `w:D ring`;
                   `h':A->C`; `h':A->C`; `u:A->D`; `p:C->D`; `q:C->D`]
           TENSOR_RING_LIFT) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
  AP_THM_TAC THEN MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN
  MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `s':C ring`; `w:D ring`;
                 `h':A->C`; `h':A->C`; `u:A->D`; `p:C->D`; `q:C->D`]
         TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[o_THM; RESTRICTION] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(f:B->C) y IN ring_carrier s'` ASSUME_TAC THENL
    [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
     RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[]]));;

let HOPF_HOMOMORPHISM_COUNIT_ANTIPODE = prove
 (`!r s s' (h:A->B) (h':A->C) d e i d' e' i' f.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_algebra (r,s') h' (d',e',i') /\
        hopf_homomorphism (r,s,s') (h,h') (d,d') f
        ==> !x. x IN ring_carrier s ==> e'(f x) = e x /\ i'(f x) = f(i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_homomorphism]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B) /\
                ring_homomorphism(r,s') (h':A->C) /\
                algebra_homomorphism (r,s,s) (h,h) (i:B->B) /\
                algebra_homomorphism (r,s',s') (h',h') (i':C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->C) x IN ring_carrier s' /\ (i:B->B) x IN ring_carrier s /\
                (f:B->C) ((i:B->B) x) IN ring_carrier s' /\
                (i':C->C) ((f:B->C) x) IN ring_carrier s'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `r:A ring`;
                   `h:A->B`; `h':A->C`; `\x:A. x`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`; `f:B->C`]
      HOPF_HOMOMORPHISM_POINTS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_SIMP_TAC[HOPF_POINT_GROUP; RING_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `s':C ring`;
                   `h:A->B`; `h':A->C`; `h':A->C`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`; `f:B->C`]
      HOPF_HOMOMORPHISM_POINTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier s') (\x:C. x)` o
      MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[HOPF_POINT_GROUP; HOPF_POINTS_IDENTITY] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM]]);;

let HOPF_HOMOMORPHISM_ANTIPODE = prove
 (`!r s (h:A->B) d e i.
     hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
     ==> hopf_homomorphism (r,s,s) (h,h) (d,d) i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hopf_homomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_ANTIPODE_COMUL_COCOMMUTATIVE THEN
    EXISTS_TAC `e:B->A` THEN ASM_REWRITE_TAC[]]);;

let HOPF_HOMOMORPHISM_CONV = prove
 (`!r s s' (h:A->B) (h':A->C) d e i d' f g.
     hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
     algebra_homomorphism (r,s',tensor_ring (r,s',s') (h',h'))
                          (h',tensor_ring_inl (r,s',s') (h',h') o h') d' /\
     hopf_homomorphism (r,s,s') (h,h') (d,d') f /\
     hopf_homomorphism (r,s,s') (h,h') (d,d') g
     ==> hopf_homomorphism (r,s,s') (h,h') (d,d')
           (hopf_conv (r,s,s') (h,h') d f g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hopf_homomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') (h':A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_ALGEBRA_STRUCTURE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `f:B->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s',s') (h':A->C,h')) (tensor_ring_inl
       (r,s',s') (h':A->C,h') o h') /\
    algebra_homomorphism (r,s',tensor_ring (r,s',s') (h':A->C,h'))
        (h',tensor_ring_inl (r,s',s') (h':A->C,h') o h') (tensor_ring_inl
        (r,s',s') (h':A->C,h')) /\
    algebra_homomorphism (r,s',tensor_ring (r,s',s') (h':A->C,h'))
        (h',tensor_ring_inl (r,s',s') (h':A->C,h') o h') (tensor_ring_inr
        (r,s',s') (h':A->C,h'))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,tensor_ring (r,s',s') (h':A->C,h'))
       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') (tensor_ring_inl
       (r,s',s') (h':A->C,h') o f) /\ algebra_homomorphism (r,s,tensor_ring
       (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o
       h') (tensor_ring_inr (r,s',s') (h':A->C,h') o f) /\ algebra_homomorphism
       (r,s,tensor_ring (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl
       (r,s',s') (h':A->C,h') o h') (tensor_ring_inl (r,s',s') (h':A->C,h') o
       g) /\ algebra_homomorphism (r,s,tensor_ring (r,s',s') (h':A->C,h'))
       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') (tensor_ring_inr
       (r,s',s') (h':A->C,h') o g)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s':C ring`; `h':A->C`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c w. algebra_homomorphism (r,s,tensor_ring (r,s',s') (h':A->C,h'))
       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h')
       (a:B->(C#C->A)->bool) /\ algebra_homomorphism (r,s,tensor_ring (r,s',s')
       (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h')
       (b:B->(C#C->A)->bool) /\ algebra_homomorphism (r,s,tensor_ring (r,s',s')
       (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h')
       (c:B->(C#C->A)->bool) /\ algebra_homomorphism (r,s,tensor_ring (r,s',s')
       (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h')
       (w:B->(C#C->A)->bool)
              ==> hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
                  (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d (a)
                  (b)) (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d (c)
                  (w)) = hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
                  (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d (a)
                  (c)) (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                  (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d (b)
                  (w))`
  (LABEL_TAC "ac") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `algebra_homomorphism (r,s,tensor_ring (r,s',s') (h':A->C,h'))
        (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') (hopf_conv
        (r,s,tensor_ring (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl
        (r,s',s') (h':A->C,h') o h') d (c:B->(C#C->A)->bool)
        (w:B->(C#C->A)->bool)) /\ algebra_homomorphism (r,s,tensor_ring
        (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s')
        (h':A->C,h') o h') (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
        (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
        (b:B->(C#C->A)->bool) (w:B->(C#C->A)->bool))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s',s')
        (h':A->C,h')`; `h:A->B`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `a:B->(C#C->A)->bool`; `b:B->(C#C->A)->bool`; `hopf_conv
                       (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
                       (c:B->(C#C->A)->bool) (w:B->(C#C->A)->bool)`]
                       HOPF_CONV_ASSOC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s',s')
        (h':A->C,h')`; `h:A->B`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `b:B->(C#C->A)->bool`; `c:B->(C#C->A)->bool`;
                       `w:B->(C#C->A)->bool`] HOPF_CONV_ASSOC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s',s')
        (h':A->C,h')`; `h:A->B`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `c:B->(C#C->A)->bool`; `b:B->(C#C->A)->bool`;
                       `w:B->(C#C->A)->bool`] HOPF_CONV_ASSOC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s',s')
        (h':A->C,h')`; `h:A->B`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `a:B->(C#C->A)->bool`; `c:B->(C#C->A)->bool`; `hopf_conv
                       (r,s,tensor_ring (r,s',s') (h':A->C,h'))
                       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
                       (b:B->(C#C->A)->bool) (w:B->(C#C->A)->bool)`]
                       HOPF_CONV_ASSOC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s',s')
        (h':A->C,h')`; `h:A->B`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `b:B->(C#C->A)->bool`; `c:B->(C#C->A)->bool`]
                     HOPF_COCOMMUTATIVE_POINTS) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `s':C ring`; `h:A->B`;
                 `h':A->C`; `h':A->C`; `d:B->(B#B->A)->bool`;
                 `hopf_conv (r,s,s') (h:A->B,h':A->C) d f g`; `hopf_conv
                     (r,s,s') (h:A->B,h':A->C) d f g`; `x:B`]
                     HOPF_CONV_TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `tensor_ring (r,s',s')
      (h':A->C,h')`; `h:A->B`;
                 `h':A->C`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                     `d:B->(B#B->A)->bool`; `f:B->C`;
                 `g:B->C`; `d':C->(C#C->A)->bool`; `hopf_conv (r,s,tensor_ring
                     (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s')
                     (h':A->C,h') o h') d (tensor_ring_inl (r,s',s')
                     (h':A->C,h') o f) (tensor_ring_inr (r,s',s')
                     (h':A->C,h') o f)`; `hopf_conv (r,s,tensor_ring (r,s',s')
                     (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s')
                     (h':A->C,h') o h') d (tensor_ring_inl (r,s',s')
                     (h':A->C,h') o g) (tensor_ring_inr (r,s',s')
                     (h':A->C,h') o g)`]
         HOPF_CONV_COMPOSE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HOPF_CONV_TENSOR_RING_MAP];
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:B) IN ring_carrier s`)])] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl
       (r,s',s') (h':A->C,h') o h') d (tensor_ring_inl (r,s',s') (h':A->C,h') o
       hopf_conv (r,s,s') (h:A->B,h':A->C) d f g) (tensor_ring_inr (r,s',s')
       (h':A->C,h') o hopf_conv (r,s,s') (h:A->B,h':A->C) d f g) = hopf_conv
       (r,s,tensor_ring (r,s',s') (h':A->C,h')) (h:A->B,tensor_ring_inl
       (r,s',s') (h':A->C,h') o h') d (hopf_conv (r,s,tensor_ring (r,s',s')
       (h':A->C,h')) (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d
       (tensor_ring_inl (r,s',s') (h':A->C,h') o f) (tensor_ring_inl (r,s',s')
       (h':A->C,h') o g)) (hopf_conv (r,s,tensor_ring (r,s',s') (h':A->C,h'))
       (h:A->B,tensor_ring_inl (r,s',s') (h':A->C,h') o h') d (tensor_ring_inr
       (r,s',s') (h':A->C,h') o f) (tensor_ring_inr (r,s',s') (h':A->C,h') o
       g))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HOPF_CONV_EQ THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `tensor_ring
         (r,s',s') (h':A->C,h')`; `h:A->B`;
                     `h':A->C`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                         `d:B->(B#B->A)->bool`; `f:B->C`;
                     `g:B->C`; `tensor_ring_inl (r,s',s') (h':A->C,h')`]
                       HOPF_CONV_COMPOSE);
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `tensor_ring
          (r,s',s') (h':A->C,h')`; `h:A->B`;
                     `h':A->C`; `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`;
                         `d:B->(B#B->A)->bool`; `f:B->C`;
                     `g:B->C`; `tensor_ring_inr (r,s',s') (h':A->C,h')`]
                       HOPF_CONV_COMPOSE)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  AP_THM_TAC THEN USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HOPF_HOMOMORPHISM_COMPOSE = prove
 (`!r (s:B ring) (s':C ring) (s'':D ring) (h:A->B) (h':A->C) (h'':A->D)
   d d' d'' f g.
     ring_homomorphism(r,s) h /\
       ring_homomorphism(s,tensor_ring (r,s,s) (h,h)) d /\
     hopf_homomorphism (r,s,s') (h,h') (d,d') f /\ hopf_homomorphism (r,s',s'')
       (h',h'') (d',d'') g
     ==> hopf_homomorphism (r,s,s'') (h,h'') (d,d'') (g o f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hopf_homomorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:B->C) x IN ring_carrier s' /\ (d:B->(B#B->A)->bool) x IN
      ring_carrier(tensor_ring (r,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
    `s:B ring` THEN
    ASM_SMT_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC TENSOR_RING_MAP_COMPOSE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hopf algebra maps given by generators (HOPF_HOMOMORPHISM_GENERATORS), and *)
(* two examples (Waterhouse 2.1). mu_gm_inclusion r n:                       *)
(* gm_ring r -> mu_ring r n, x |-> x and y |-> x^(n-1), the closed immersion *)
(* of mu_n in G_m; on points it is the inclusion of the n-th roots of unity  *)
(* in the units (MU_GM_INCLUSION_POINTS). gm_power r n: x |-> x^n,           *)
(* y |-> y^n, the n-th power map of G_m; on points it is u |-> u^n           *)
(* (GM_POWER_POINTS).                                                        *)
(* ------------------------------------------------------------------------- *)

let HOPF_HOMOMORPHISM_GENERATORS = prove
 (`!r s s' (h:A->B) (h':A->C) d d' f g.
        ring_homomorphism(r,s) h /\
        ring_carrier(subring_generated s (IMAGE h (ring_carrier r) UNION g)) =
        ring_carrier s /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s',tensor_ring (r,s',s') (h',h'))
                             (h',tensor_ring_inl (r,s',s') (h',h') o h') d' /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        (!x. x IN g /\ x IN ring_carrier s
             ==> d'(f x) =
                 tensor_ring_map (r,s,s,s',s') (h,h,h',h') (f,f) (d x))
        ==> hopf_homomorphism (r,s,s') (h,h') (d,d') f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hopf_homomorphism] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') (h':A->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ALGEBRA_STRUCTURE]; ALL_TAC] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `tensor_ring (r,s',s') (h':A->C,h')`; `h:A->B`;
    `tensor_ring_inl (r,s',s') (h':A->C,h') o h'`; `g:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s':C ring`; `h':A->C`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`tensor_ring (r,s,s) (h:A->B,h)`;
                          `tensor_ring_inl (r,s,s) (h:A->B,h) o h`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s':C ring`;
                   `s':C ring`; `h:A->B`; `h:A->B`; `h':A->C`; `h':A->C`;
                   `f:B->C`; `f:B->C`] TENSOR_RING_MAP) THEN
    ASM_SIMP_TAC[]]);;

let mu_gm_inclusion = new_definition
 `mu_gm_inclusion (r:A ring) n =
        poly_quotient_lift (r,mu_ring r n) (:bool) {gm_relation r}
          (mu_const r n)
          (\b. if b then mu_var r n
               else ring_pow (mu_ring r n) (mu_var r n) (n - 1))`;;

let MU_GM_INCLUSION = prove
 (`!(r:A ring) n.
        ~(n = 0)
        ==> algebra_homomorphism (r,gm_ring r,mu_ring r n)
                                 (gm_const r,mu_const r n)
                                 (mu_gm_inclusion r n) /\
            mu_gm_inclusion r n (gm_var r T) = mu_var r n /\
            mu_gm_inclusion r n (gm_var r F) =
            ring_pow (mu_ring r n) (mu_var r n) (n - 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `(:bool)`;
                 `{gm_relation (r:A ring)}`; `mu_const (r:A ring) n`;
                 `\b. if b then mu_var (r:A ring) n
                      else ring_pow (mu_ring r n) (mu_var r n) (n - 1)`]
         POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM gm_ring; GSYM gm_const; GSYM gm_var; GSYM mu_gm_inclusion;
              IN_UNIV; SING_SUBSET; GM_RELATION_IN_CARRIER; IN_SING;
              FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[GM_RELATION; RING_POW; COND_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[MU_POW_PRED; RING_SUB_REFL; RING_1]];
    SIMP_TAC[]]);;

let HOPF_HOMOMORPHISM_MU_GM = prove
 (`!(r:A ring) n.
        ~(n = 0)
        ==> hopf_homomorphism (r,gm_ring r,mu_ring r n)
          (gm_const r,mu_const r n)
                              (gm_comul r,mu_comul r n) (mu_gm_inclusion r n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_HOPF_MAPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_GM_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HOPF_HOMOMORPHISM_GENERATORS THEN
  EXISTS_TAC `{gm_var (r:A ring) T,gm_var r F}` THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; IN_INSERT] THEN
  REWRITE_TAC[TAUT `(a \/ b) /\ c ==> d <=> (a ==> c ==> d) /\ (b ==> c ==> d)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `gm_ring (r:A ring)`;
                 `mu_ring (r:A ring) n`; `mu_ring (r:A ring) n`;
                 `gm_const (r:A ring)`; `gm_const (r:A ring)`;
                 `mu_const (r:A ring) n`; `mu_const (r:A ring) n`;
                 `mu_gm_inclusion (r:A ring) n`; `mu_gm_inclusion (r:A ring) n`]
         TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                       check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(mu_ring r n,tensor_ring (r,mu_ring r n,mu_ring r n)
                      (mu_const r n,mu_const (r:A ring) n))
    (tensor_ring_inl (r,mu_ring r n,mu_ring r n)
     (mu_const r n,mu_const (r:A ring) n)) /\
    ring_homomorphism(mu_ring r n,tensor_ring (r,mu_ring r n,mu_ring r n)
                      (mu_const r n,mu_const (r:A ring) n))
      (tensor_ring_inr (r,mu_ring r n,mu_ring r n)
       (mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r T) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r T) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r F) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r F) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gm_ring (r:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,mu_ring r n,mu_ring r n)
    (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
    ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                 (mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring_inr (r,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
      ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                   (mu_const r n,mu_const (r:A ring) n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `mu_ring (r:A ring) n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
                 mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl)) THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW]);;

let MU_GM_INCLUSION_POINTS = prove
 (`!r w (u:A->D) n p.
        ~(n = 0) /\ p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u)
        ==> RESTRICTION (ring_carrier(gm_ring r)) (p o mu_gm_inclusion r n)
                        (gm_var r T) =
            p(mu_var r n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_GM_INCLUSION) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM]);;

let gm_power = new_definition
 `gm_power (r:A ring) n =
        poly_quotient_lift (r,gm_ring r) (:bool) {gm_relation r} (gm_const r)
          (\b. ring_pow (gm_ring r) (gm_var r b) n)`;;

let GM_POWER = prove
 (`!(r:A ring) n.
        algebra_homomorphism (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                             (gm_power r n) /\
        !b. gm_power r n (gm_var r b) = ring_pow (gm_ring r) (gm_var r b) n`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `(:bool)`;
                 `{gm_relation (r:A ring)}`; `gm_const (r:A ring)`;
                 `\b. ring_pow (gm_ring r) (gm_var (r:A ring) b) n`]
         POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM gm_ring; GSYM gm_const; GSYM gm_var; GSYM gm_power;
              IN_UNIV; SING_SUBSET; GM_RELATION_IN_CARRIER; IN_SING;
              FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[GM_RELATION; RING_POW] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE; RING_SUB_REFL; RING_1];
    SIMP_TAC[]]);;

let HOPF_HOMOMORPHISM_GM_POWER = prove
 (`!(r:A ring) n.
        hopf_homomorphism (r,gm_ring r,gm_ring r) (gm_const r,gm_const r)
                          (gm_comul r,gm_comul r) (gm_power r n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] GM_POWER) THEN STRIP_TAC THEN
  MATCH_MP_TAC HOPF_HOMOMORPHISM_GENERATORS THEN
  EXISTS_TAC `{gm_var (r:A ring) T,gm_var r F}` THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; IN_INSERT] THEN
  REWRITE_TAC[TAUT `(a \/ b) /\ c ==> d <=> (a ==> c ==> d) /\ (b ==> c ==> d)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `gm_ring (r:A ring)`;
                 `gm_ring (r:A ring)`; `gm_ring (r:A ring)`;
                 `gm_const (r:A ring)`; `gm_const (r:A ring)`;
                 `gm_const (r:A ring)`; `gm_const (r:A ring)`;
                 `gm_power (r:A ring) n`; `gm_power (r:A ring) n`]
         TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                       check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(gm_ring r,tensor_ring (r,gm_ring r,gm_ring r)
                      (gm_const r,gm_const (r:A ring)))
    (tensor_ring_inl (r,gm_ring r,gm_ring r)
     (gm_const r,gm_const (r:A ring))) /\
    ring_homomorphism(gm_ring r,tensor_ring (r,gm_ring r,gm_ring r)
                      (gm_const r,gm_const (r:A ring)))
      (tensor_ring_inr (r,gm_ring r,gm_ring r)
       (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r T) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r T) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inl (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r F) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring))) /\
    tensor_ring_inr (r,gm_ring r,gm_ring r) (gm_const r,gm_const (r:A ring))
      (gm_var r F) IN ring_carrier(tensor_ring (r,gm_ring r,gm_ring r)
                                   (gm_const r,gm_const (r:A ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gm_ring (r:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
                 mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl)) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW]);;

let GM_POWER_POINTS = prove
 (`!r w (u:A->D) n q.
        q IN hopf_points (r,gm_ring r,w) (gm_const r,u) /\
        ring_homomorphism(r,w) u
        ==> RESTRICTION (ring_carrier(gm_ring r)) (q o gm_power r n)
                        (gm_var r T) =
            ring_pow w (q(gm_var r T)) n`,
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] GM_POWER) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THEN STRIP_TAC THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl)));;

(* ------------------------------------------------------------------------- *)
(* Cocommutativity. It suffices to check swap o d = d on generators          *)
(* (HOPF_COCOMMUTATIVE_GENERATORS), so G_a, G_m, mu_n and alpha_p are        *)
(* cocommutative. Conversely, if the group of points in s (x) s is abelian   *)
(* then s is cocommutative (HOPF_COCOMMUTATIVE_ABELIAN: inl * inr = d, by    *)
(* TENSOR_RING_LIFT_INJECTIONS of algebras.ml).                              *)
(* ------------------------------------------------------------------------- *)

let HOPF_COCOMMUTATIVE_GENERATORS = prove
 (`!r s (h:A->B) d e i g.
        hopf_algebra (r,s) h (d,e,i) /\
        ring_carrier(subring_generated s (IMAGE h (ring_carrier r) UNION g)) =
        ring_carrier s /\
        (!x. x IN g /\ x IN ring_carrier s
             ==> hopf_conv (r,s,tensor_ring (r,s,s) (h,h))
                           (h,tensor_ring_inl (r,s,s) (h,h) o h) d
                           (tensor_ring_inr (r,s,s) (h,h))
                           (tensor_ring_inl (r,s,s) (h,h)) x = d x)
        ==> hopf_cocommutative (r,s) h d`,
  REWRITE_TAC[hopf_algebra; hopf_cocommutative] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `tensor_ring (r,s,s) (h:A->B,h)`; `h:A->B`;
    `tensor_ring_inl (r,s,s) (h:A->B,h) o h`; `g:B->bool`] THEN
  ASM_SIMP_TAC[HOPF_CONV; ETA_AX; ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR]);;

let HOPF_COCOMMUTATIVE_ABELIAN = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\
        abelian_group(hopf_point_group (r,s,tensor_ring (r,s,s) (h,h))
                        (h,tensor_ring_inl (r,s,s) (h,h) o h) (d,e,i))
        ==> hopf_cocommutative (r,s) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
                     (tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,s,s) (h:A->B,h)`;
                 `h:A->B`; `tensor_ring_inl (r,s,s) (h:A->B,h) o h`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
                   HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `abelian_group(hopf_point_group (r,s,tensor_ring (r,s,s) (h,h))
                 (h,tensor_ring_inl (r,s,s) (h,h) o h) (d,e:B->A,i:B->B))` THEN
  ASM_REWRITE_TAC[abelian_group; IN_HOPF_POINTS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`RESTRICTION (ring_carrier s) (tensor_ring_inr (r,s,s) (h:A->B,h))`;
    `RESTRICTION (ring_carrier s) (tensor_ring_inl (r,s,s) (h:A->B,h))`]) THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; ALGEBRA_HOMOMORPHISM_RESTRICTION;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,tensor_ring (r,s,s) (h:A->B,h))
    (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)
    (RESTRICTION (ring_carrier s) (tensor_ring_inr (r,s,s) (h:A->B,h)))
    (RESTRICTION (ring_carrier s) (tensor_ring_inl (r,s,s) (h:A->B,h))) =
    hopf_conv (r,s,tensor_ring (r,s,s) (h:A->B,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)
      (tensor_ring_inr (r,s,s) (h:A->B,h))
      (tensor_ring_inl (r,s,s) (h:A->B,h)) /\
    hopf_conv (r,s,tensor_ring (r,s,s) (h:A->B,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)
      (RESTRICTION (ring_carrier s) (tensor_ring_inl (r,s,s) (h:A->B,h)))
      (RESTRICTION (ring_carrier s) (tensor_ring_inr (r,s,s) (h:A->B,h))) =
    hopf_conv (r,s,tensor_ring (r,s,s) (h:A->B,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h) (d:B->(B#B->A)->bool)
      (tensor_ring_inl (r,s,s) (h:A->B,h)) (tensor_ring_inr (r,s,s) (h:A->B,h))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION];
    DISCH_TAC] THEN
  REWRITE_TAC[hopf_cocommutative] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_INJECTIONS THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[]);;

let HOPF_COCOMMUTATIVE_GA = prove
 (`!r:A ring. hopf_cocommutative (r,poly_ring r (:1)) (poly_const r)
   (ga_comul r)`,
  GEN_TAC THEN MATCH_MP_TAC HOPF_COCOMMUTATIVE_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`ga_counit (r:A ring)`; `ga_antipode (r:A ring)`;
                        `{poly_var (r:A ring) one}`] THEN
  MP_TAC(ISPEC `r:A ring` GA_HOPF_MAPS) THEN STRIP_TAC THEN
  REWRITE_TAC[HOPF_ALGEBRA_GA; IN_SING] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `IMAGE (f:A->B) s UNION {a} = a INSERT IMAGE f s`] THEN
    REWRITE_TAC[POLY_SUBRING_GENERATED_1];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HOPF_CONV_PRIMITIVE
                        (lhand w))) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
  SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; RING_HOMOMORPHISM_TENSOR_RING_INR;
           RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV]);;

let HOPF_COCOMMUTATIVE_GM = prove
 (`!r:A ring. hopf_cocommutative (r,gm_ring r) (gm_const r) (gm_comul r)`,
  GEN_TAC THEN MATCH_MP_TAC HOPF_COCOMMUTATIVE_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`gm_counit (r:A ring)`; `gm_antipode (r:A ring)`;
                        `{gm_var (r:A ring) T,gm_var r F}`] THEN
  MP_TAC(ISPEC `r:A ring` GM_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HOPF_ALGEBRA_GM; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HOPF_CONV_GROUPLIKE
                        (lhand w))) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `gm_ring (r:A ring)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
               RING_HOMOMORPHISM_TENSOR_RING_INR]);;

let HOPF_COCOMMUTATIVE_MU = prove
 (`!(r:A ring) n.
        ~(n = 0) ==> hopf_cocommutative (r,mu_ring r n) (mu_const r n)
          (mu_comul r n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_COCOMMUTATIVE_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`mu_counit (r:A ring) n`; `mu_antipode (r:A ring) n`;
                        `{mu_var (r:A ring) n}`] THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_MU; IN_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HOPF_CONV_GROUPLIKE
                        (lhand w))) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `mu_ring (r:A ring) n` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
               RING_HOMOMORPHISM_TENSOR_RING_INR]);;

let HOPF_COCOMMUTATIVE_ALPHA = prove
 (`!(r:A ring) p.
        prime p /\ ring_of_num r p = ring_0 r
        ==> hopf_cocommutative (r,alpha_ring r p) (alpha_const r p)
                               (alpha_comul r p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_COCOMMUTATIVE_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`alpha_counit (r:A ring) p`;
                        `alpha_antipode (r:A ring) p`;
                        `{alpha_var (r:A ring) p}`] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`] ALPHA_HOPF_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_ALPHA; IN_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) HOPF_CONV_PRIMITIVE
                        (lhand w))) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `alpha_ring (r:A ring) p` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
               RING_HOMOMORPHISM_TENSOR_RING_INR]);;

(* ------------------------------------------------------------------------- *)
(* Constant groups (Waterhouse 2.3), I: the ring. An algebra map out of a    *)
(* finite product is a sum over orthogonal idempotents summing to 1          *)
(* (ALGEBRA_HOMOMORPHISM_IDEMPOTENT_SUM, from                                *)
(* RING_HOMOMORPHISM_IDEMPOTENT_SUM of modules.ml). cgroup_ring r G is r^G,  *)
(* the product_ring over the carrier of a finite group G, with the constants *)
(* cgroup_const, the idempotents cgroup_idem r G a (the indicator e_a of a)  *)
(* and the translations cgroup_shift G a f = f(a * -). Every f is sum_a e_a  *)
(* * f(a) (CGROUP_DECOMPOSE).                                                *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_IDEMPOTENT_SUM = prove
 (`!r s w (h:A->B) (u:A->D) k (t:K->D) (f:K->B->D).
        ring_homomorphism(r,w) u /\ FINITE k /\
        (!a. a IN k ==> t a IN ring_carrier w) /\
        (!a b. a IN k /\ b IN k
               ==> ring_mul w (t a) (t b) = if a = b then t a else ring_0 w) /\
        ring_sum w k t = ring_1 w /\
        (!a. a IN k ==> algebra_homomorphism (r,s,w) (h,u) (f a))
        ==> algebra_homomorphism (r,s,w) (h,u)
              (\x. ring_sum w k (\a. ring_mul w (t a) (f a x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism;
    TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]) THEN
  REWRITE_TAC[algebra_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IDEMPOTENT_SUM THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->D) c IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum w k (\a:K. ring_mul w (t a) ((u:A->D) c))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_RMUL; ETA_AX; RING_MUL_LID]]]);;

let cgroup_ring = new_definition
 `cgroup_ring (r:A ring) (G:K group) = product_ring (group_carrier G) (\g. r)`;;

let cgroup_const = new_definition
 `cgroup_const (r:A ring) (G:K group) (c:A) =
        RESTRICTION (group_carrier G) (\g. c)`;;

let cgroup_idem = new_definition
 `cgroup_idem (r:A ring) (G:K group) (a:K) =
        RESTRICTION (group_carrier G)
                    (\g. if g = a then ring_1 r else ring_0 r)`;;

let cgroup_shift = new_definition
 `cgroup_shift (G:K group) (a:K) (f:K->A) =
        RESTRICTION (group_carrier G) (\g. f(group_mul G a g))`;;

let IN_CGROUP_RING = prove
 (`!(r:A ring) (G:K group) f.
        f IN ring_carrier(cgroup_ring r G) <=>
        f IN EXTENSIONAL (group_carrier G) /\
        !g. g IN group_carrier G ==> f g IN ring_carrier r`,
  REWRITE_TAC[cgroup_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[IN]);;

let RING_SUM_CGROUP_RING = prove
 (`!(r:A ring) (G:K group) t (f:L->K->A).
        FINITE t /\ (!a. a IN t ==> f a IN ring_carrier(cgroup_ring r G))
        ==> ring_sum (cgroup_ring r G) t f =
            RESTRICTION (group_carrier G) (\g. ring_sum r t (\a. f a g))`,
  REWRITE_TAC[cgroup_ring] THEN SIMP_TAC[RING_SUM_PRODUCT_RING]);;

let CGROUP_CONST = prove
 (`!(r:A ring) (G:K group).
        ring_homomorphism(r,cgroup_ring r G) (cgroup_const r G) /\
        cgroup_const r G (ring_0 r) = ring_0(cgroup_ring r G) /\
        cgroup_const r G (ring_1 r) = ring_1(cgroup_ring r G) /\
        (!c. c IN ring_carrier r
             ==> cgroup_const r G c IN ring_carrier(cgroup_ring r G)) /\
        (!c g. g IN group_carrier G ==> cgroup_const r G c g = c)`,
  REWRITE_TAC[ring_homomorphism; cgroup_ring; cgroup_const; PRODUCT_RING;
              SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

let CGROUP_IDEM = prove
 (`!(r:A ring) (G:K group) a.
        cgroup_idem r G a IN ring_carrier(cgroup_ring r G) /\
        !g. g IN group_carrier G
            ==> cgroup_idem r G a g = if g = a then ring_1 r else ring_0 r`,
  REWRITE_TAC[IN_CGROUP_RING; cgroup_idem; RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let CGROUP_IDEM_MUL = prove
 (`!(r:A ring) (G:K group) a b.
        ring_mul (cgroup_ring r G) (cgroup_idem r G a) (cgroup_idem r G b) =
        if a = b then cgroup_idem r G a else ring_0(cgroup_ring r G)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[cgroup_idem; cgroup_ring; PRODUCT_RING;
                  RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1] THEN
  ASM_MESON_TAC[]);;

let CGROUP_IDEM_SUM = prove
 (`!(r:A ring) (G:K group).
        FINITE(group_carrier G)
        ==> ring_sum (cgroup_ring r G) (group_carrier G) (cgroup_idem r G) =
            ring_1(cgroup_ring r G) /\
            ring_sum (cgroup_ring r G) (group_carrier G)
                     (\a. cgroup_idem r G (group_inv G a)) =
            ring_1(cgroup_ring r G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[] `(x:K->A) = z /\ y = x ==> x = z /\ y = z`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CGROUP_RING; CGROUP_IDEM] THEN
    REWRITE_TAC[cgroup_ring; PRODUCT_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[CGROUP_IDEM; RING_SUM_DELTA_GEN; RING_1];
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`group_inv (G:K group)`; `group_inv (G:K group)`] THEN
    SIMP_TAC[GROUP_INV; GROUP_INV_INV]]);;

let CGROUP_IDEM_COMPONENT = prove
 (`!(r:A ring) (G:K group) a x.
        a IN group_carrier G /\ x IN ring_carrier(cgroup_ring r G)
        ==> ring_mul (cgroup_ring r G) (cgroup_idem r G a) x =
            ring_mul (cgroup_ring r G) (cgroup_const r G (x a))
                     (cgroup_idem r G a)`,
  REWRITE_TAC[IN_CGROUP_RING] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[cgroup_idem; cgroup_const; cgroup_ring; PRODUCT_RING;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO]);;

let CGROUP_DECOMPOSE = prove
 (`!(r:A ring) (G:K group) f.
        FINITE(group_carrier G) /\ f IN ring_carrier(cgroup_ring r G)
        ==> ring_sum (cgroup_ring r G) (group_carrier G)
             (\a. ring_mul (cgroup_ring r G) (cgroup_idem r G a)
                           (cgroup_const r G (f a))) = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CGROUP_RING]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_CGROUP_RING o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; CGROUP_IDEM; CGROUP_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `RESTRICTION (group_carrier G) (f:K->A)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:K` THEN
    DISCH_TAC THEN REWRITE_TAC[cgroup_ring; PRODUCT_RING] THEN
    ASM_SIMP_TAC[RESTRICTION; CGROUP_IDEM; CGROUP_CONST; COND_RAND;
                 COND_RATOR; RING_MUL_LID; RING_MUL_LZERO; RING_SUM_DELTA_GEN];
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let CGROUP_SHIFT = prove
 (`!(r:A ring) (G:K group) a.
        a IN group_carrier G
        ==> algebra_homomorphism (r,cgroup_ring r G,cgroup_ring r G)
             (cgroup_const r G,cgroup_const r G) (cgroup_shift G a)`,
  REWRITE_TAC[algebra_homomorphism; ring_homomorphism; cgroup_shift;
              cgroup_const; cgroup_ring; PRODUCT_RING; SUBSET;
              FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let CGROUP_SHIFT_IN_CARRIER = prove
 (`!(r:A ring) (G:K group) a f.
        a IN group_carrier G /\ f IN ring_carrier(cgroup_ring r G)
        ==> cgroup_shift G a f IN ring_carrier(cgroup_ring r G)`,
  SIMP_TAC[IN_CGROUP_RING; cgroup_shift; RESTRICTION_IN_EXTENSIONAL;
           RESTRICTION; GROUP_MUL]);;

let CGROUP_SHIFT_APPLY = prove
 (`!(G:K group) a (f:K->A) g.
        g IN group_carrier G ==> cgroup_shift G a f g = f(group_mul G a g)`,
  SIMP_TAC[cgroup_shift; RESTRICTION]);;

let CGROUP_SHIFT_ID = prove
 (`!(r:A ring) (G:K group) f.
        f IN ring_carrier(cgroup_ring r G)
        ==> cgroup_shift G (group_id G) f = f`,
  REWRITE_TAC[IN_CGROUP_RING; cgroup_shift] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `RESTRICTION (group_carrier G) (f:K->A)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[GROUP_MUL_LID];
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let CGROUP_SHIFT_SHIFT = prove
 (`!(G:K group) a b (f:K->A).
        a IN group_carrier G /\ b IN group_carrier G
        ==> cgroup_shift G b (cgroup_shift G a f) =
            cgroup_shift G (group_mul G a b) f`,
  REWRITE_TAC[cgroup_shift; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_MUL_ASSOC]);;

let CGROUP_SHIFT_IDEM = prove
 (`!(r:A ring) (G:K group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> cgroup_shift G a (cgroup_idem r G b) =
            cgroup_idem r G (group_mul G (group_inv G a) b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cgroup_shift; cgroup_idem; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THENL [DISCH_THEN(SUBST1_TAC o SYM); DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
               GROUP_MUL_LID; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Constant groups, II: the Hopf algebra. The comultiplication is            *)
(* d f = sum_a e_a (x) f(a * -), so d e_c = sum_{ab = c} e_a (x) e_b and     *)
(* (p * q)(f) = sum_a p(e_a) q(f(a * -)) (CGROUP_CONV); the counit is        *)
(* f |-> f(1) and the antipode f |-> f o inv. The Hopf laws come from the    *)
(* group laws (HOPF_ALGEBRA_CGROUP). If w is nontrivial and connected (its   *)
(* only idempotents are 0 and 1), evaluation at a gives an isomorphism from  *)
(* G to the group of points in w (CGROUP_POINT_GROUP): a point sends the e_a *)
(* to orthogonal idempotents summing to 1, hence to the indicator of a       *)
(* single a.                                                                 *)
(* ------------------------------------------------------------------------- *)

let cgroup_comul = new_definition
 `cgroup_comul (r:A ring) (G:K group) =
        \f:K->A.
         ring_sum (tensor_ring (r,cgroup_ring r G,cgroup_ring r G)
                               (cgroup_const r G,cgroup_const r G))
                  (group_carrier G)
          (\a. ring_mul (tensor_ring (r,cgroup_ring r G,cgroup_ring r G)
                                     (cgroup_const r G,cgroup_const r G))
                 (tensor_ring_inl (r,cgroup_ring r G,cgroup_ring r G)
                                  (cgroup_const r G,cgroup_const r G)
                                  (cgroup_idem r G a))
                 (tensor_ring_inr (r,cgroup_ring r G,cgroup_ring r G)
                                  (cgroup_const r G,cgroup_const r G)
                                  (cgroup_shift G a f)))`;;

let cgroup_counit = new_definition
 `cgroup_counit (r:A ring) (G:K group) (f:K->A) = f(group_id G)`;;

let cgroup_antipode = new_definition
 `cgroup_antipode (r:A ring) (G:K group) (f:K->A) =
        RESTRICTION (group_carrier G) (\g. f(group_inv G g))`;;

let CGROUP_HOPF_VALUES = prove
 (`(!(r:A ring) (G:K group) a f.
        a IN group_carrier G
        ==> cgroup_counit r G (cgroup_shift G a f) = f a) /\
   (!(r:A ring) (G:K group) a.
        cgroup_counit r G (cgroup_idem r G a) =
        if group_id G = a then ring_1 r else ring_0 r) /\
   (!(r:A ring) (G:K group) a.
        a IN group_carrier G
        ==> cgroup_antipode r G (cgroup_idem r G a) =
            cgroup_idem r G (group_inv G a)) /\
   (!(r:A ring) (G:K group) a f.
        a IN group_carrier G
        ==> cgroup_antipode r G (cgroup_shift G a f) a = f(group_id G)) /\
   (!(r:A ring) (G:K group) f.
        f IN ring_carrier(cgroup_ring r G)
        ==> cgroup_antipode r G f IN ring_carrier(cgroup_ring r G))`,
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[cgroup_counit; cgroup_shift; RESTRICTION; GROUP_ID;
             GROUP_MUL_RID];
    SIMP_TAC[cgroup_counit; cgroup_idem; RESTRICTION; GROUP_ID];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[cgroup_antipode; cgroup_idem; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THENL [DISCH_THEN(SUBST1_TAC o SYM); DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    SIMP_TAC[cgroup_antipode; cgroup_shift; RESTRICTION; GROUP_INV;
             GROUP_MUL_RINV];
    SIMP_TAC[IN_CGROUP_RING; cgroup_antipode; RESTRICTION_IN_EXTENSIONAL;
             RESTRICTION; GROUP_INV]]);;

let CGROUP_HOPF_MAPS = prove
 (`!(r:A ring) (G:K group).
        FINITE(group_carrier G)
        ==> algebra_homomorphism
             (r,cgroup_ring r G,
              tensor_ring (r,cgroup_ring r G,cgroup_ring r G)
                          (cgroup_const r G,cgroup_const r G))
             (cgroup_const r G,
              tensor_ring_inl (r,cgroup_ring r G,cgroup_ring r G)
                              (cgroup_const r G,cgroup_const r G) o
              cgroup_const r G)
             (cgroup_comul r G) /\
            algebra_homomorphism (r,cgroup_ring r G,r)
             (cgroup_const r G,(\x. x)) (cgroup_counit r G) /\
            algebra_homomorphism (r,cgroup_ring r G,cgroup_ring r G)
             (cgroup_const r G,cgroup_const r G) (cgroup_antipode r G)`,
  REPEAT STRIP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[algebra_homomorphism; ring_homomorphism; cgroup_counit;
                cgroup_const; cgroup_ring; PRODUCT_RING; SUBSET;
                FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[RESTRICTION; GROUP_ID];
    REWRITE_TAC[algebra_homomorphism; ring_homomorphism; cgroup_antipode;
                cgroup_const; cgroup_ring; PRODUCT_RING; SUBSET;
                FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; GROUP_INV]] THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`]
         RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`]
         ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR) THEN
  REWRITE_TAC[CGROUP_CONST] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[cgroup_comul] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IDEMPOTENT_SUM THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `cgroup_ring (r:A ring) (G:K group)` THEN
    ASM_REWRITE_TAC[CGROUP_CONST];
    ASSUM_LIST(fun thl -> SIMP_TAC(mapfilter (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl @
      [CGROUP_IDEM]));
    ASSUM_LIST(fun thl -> SIMP_TAC(map GSYM (mapfilter
      (MATCH_MP RING_HOMOMORPHISM_MUL) thl) @
      mapfilter (MATCH_MP RING_HOMOMORPHISM_0) thl @
      [CGROUP_IDEM; CGROUP_IDEM_MUL; COND_RAND; COND_ID]));
    TRANS_TAC EQ_TRANS
     `tensor_ring_inl (r:A ring,cgroup_ring r G,cgroup_ring r G)
         (cgroup_const r G,cgroup_const r (G:K group))
         (ring_sum (cgroup_ring r G) (group_carrier G) (cgroup_idem r G))` THEN
    CONJ_TAC THENL
     [ASSUM_LIST(fun thl -> ASM_SIMP_TAC(mapfilter (MATCH_MP
        RING_HOMOMORPHISM_SUM) thl @ [CGROUP_IDEM; o_DEF]));
      ASSUM_LIST(fun thl -> ASM_SIMP_TAC(mapfilter (MATCH_MP
        RING_HOMOMORPHISM_1) thl @ [CGROUP_IDEM_SUM]))];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`cgroup_ring (r:A ring) (G:K group)`;
      `cgroup_const (r:A ring) (G:K group)`] THEN
    ASM_SIMP_TAC[CGROUP_SHIFT; ETA_AX]]);;

let CGROUP_CONV = prove
 (`!(r:A ring) (G:K group) (w:D ring) u p q f.
        FINITE(group_carrier G) /\
        algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u) p /\
        algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u) q /\
        f IN ring_carrier(cgroup_ring r G)
        ==> hopf_conv (r,cgroup_ring r G,w) (cgroup_const r G,u)
                      (cgroup_comul r G) p q f =
            ring_sum w (group_carrier G)
             (\a. ring_mul w (p(cgroup_idem r G a)) (q(cgroup_shift G a f)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `u:A->D`; `p:(K->A)->D`; `q:(K->A)->D`] TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CGROUP_CONST]; REWRITE_TAC[algebra_homomorphism]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`]
         RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_ring (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`;
                 `cgroup_const (r:A ring) (G:K group)`]
         RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  REWRITE_TAC[CGROUP_CONST] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> ring_mul (tensor_ring (r,cgroup_ring r G,cgroup_ring r G)
                       (cgroup_const r G,cgroup_const (r:A ring) (G:K group)))
              (tensor_ring_inl (r,cgroup_ring r G,cgroup_ring r G)
                 (cgroup_const r G,cgroup_const r G) (cgroup_idem r G a))
              (tensor_ring_inr (r,cgroup_ring r G,cgroup_ring r G)
                 (cgroup_const r G,cgroup_const r G) (cgroup_shift G a f))
            IN ring_carrier (tensor_ring (r,cgroup_ring r G,cgroup_ring r G)
                               (cgroup_const r G,cgroup_const r G))`
  ASSUME_TAC THENL
   [ASSUM_LIST(fun thl -> ASM_SIMP_TAC(mapfilter (MATCH_MP (REWRITE_RULE
      [IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl @
      [RING_MUL; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER]));
    ALL_TAC] THEN
  REWRITE_TAC[cgroup_comul] THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (mapfilter (MATCH_MP RING_HOMOMORPHISM_SUM) thl @
    mapfilter (MATCH_MP (REWRITE_RULE[IMP_CONJ]
                         RING_HOMOMORPHISM_IN_CARRIER)) thl @
    [RING_MUL; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER; o_DEF])) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
    mapfilter (MATCH_MP (REWRITE_RULE[IMP_CONJ]
                         RING_HOMOMORPHISM_IN_CARRIER)) thl @
    [CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER])));;

let CGROUP_CONV_ASSOC = prove
 (`!(r:A ring) (G:K group) (w:D ring) u p q t f.
        FINITE(group_carrier G) /\
        algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u) p /\
        algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u) q /\
        algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u) t /\
        f IN ring_carrier(cgroup_ring r G)
        ==> hopf_conv (r,cgroup_ring r G,w) (cgroup_const r G,u)
              (cgroup_comul r G)
              (hopf_conv (r,cgroup_ring r G,w) (cgroup_const r G,u)
                         (cgroup_comul r G) p q) t f =
            hopf_conv (r,cgroup_ring r G,w) (cgroup_const r G,u)
              (cgroup_comul r G) p
              (hopf_conv (r,cgroup_ring r G,w) (cgroup_const r G,u)
                         (cgroup_comul r G) q t) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] CGROUP_HOPF_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(cgroup_ring r G)
        ==> (p:(K->A)->D) x IN ring_carrier w /\ q x IN ring_carrier w /\
            t x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `cgroup_ring (r:A ring) (G:K group)` THEN
    ASM_SMT_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CGROUP_CONV; HOPF_CONV; CGROUP_CONST; CGROUP_IDEM;
               CGROUP_SHIFT_IN_CARRIER; CGROUP_SHIFT_SHIFT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (group_carrier G) (\a. ring_sum w (group_carrier G) (\x.
      ring_mul w (ring_mul w ((p:(K->A)->D) (cgroup_idem r G a))
                             (q (cgroup_shift G a (cgroup_idem r G x))))
                 (t (cgroup_shift G x (f:K->A)))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier G) (\x. ring_sum w (group_carrier G) (\a.
        ring_mul w (ring_mul w ((p:(K->A)->D) (cgroup_idem r G a))
                               (q (cgroup_shift G a (cgroup_idem r G x))))
                   (t (cgroup_shift G x (f:K->A)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[RING_MUL; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[RING_MUL; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier G) (\b.
        ring_mul w ((p:(K->A)->D) (cgroup_idem r G a))
          (ring_mul w (q (cgroup_idem r G b))
                      (t (cgroup_shift G (group_mul G a b) (f:K->A)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
      MAP_EVERY EXISTS_TAC
       [`\x:K. group_mul G (group_inv G a) x`; `\b:K. group_mul G a b`] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RINV; GROUP_MUL_LID; CGROUP_SHIFT_IDEM] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(GEN_ALL(RING_RULE
       `ring_mul (r:D ring) a (ring_mul r b c) =
        ring_mul r (ring_mul r a b) c`)) THEN
      ASM_SIMP_TAC[CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER];
      TRANS_TAC EQ_TRANS
       `ring_mul w ((p:(K->A)->D) (cgroup_idem r G a))
          (ring_sum w (group_carrier G) (\b.
             ring_mul w (q (cgroup_idem r G b))
               (t (cgroup_shift G (group_mul G a b) (f:K->A)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_MESON_TAC[RING_MUL; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER;
                      GROUP_MUL; FINITE_IMAGE];
        AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
        X_GEN_TAC `b:K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[CGROUP_SHIFT_SHIFT]]]]);;

let HOPF_ALGEBRA_CGROUP = prove
 (`!(r:A ring) (G:K group).
        FINITE(group_carrier G)
        ==> hopf_algebra (r,cgroup_ring r G) (cgroup_const r G)
             (cgroup_comul r G,cgroup_counit r G,cgroup_antipode r G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] CGROUP_HOPF_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[hopf_algebra; CGROUP_CONST] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,cgroup_ring r G,cgroup_ring r G)
      (cgroup_const r G,cgroup_const r G)
      (cgroup_const r G o cgroup_counit (r:A ring) (G:K group)) /\
    algebra_homomorphism (r,cgroup_ring r G,cgroup_ring r G)
      (cgroup_const r G,cgroup_const r G) (\x:K->A. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP; CGROUP_CONST];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `f:K->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CGROUP_RING]) THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CGROUP_CONV; o_THM; CGROUP_HOPF_VALUES; COND_RAND;
                   COND_RATOR; CGROUP_CONST; RING_MUL_LID; RING_MUL_LZERO;
                   CGROUP_SHIFT_IN_CARRIER; RING_SUM_DELTA_GEN; GROUP_ID] THEN
      ASM_MESON_TAC[CGROUP_SHIFT_ID];
      ASM_SIMP_TAC[CGROUP_CONV; o_THM; CGROUP_HOPF_VALUES; CGROUP_DECOMPOSE];
      ASM_SIMP_TAC[CGROUP_CONV; CGROUP_HOPF_VALUES; CGROUP_IDEM_COMPONENT;
                   GROUP_INV; CGROUP_SHIFT_IN_CARRIER; CGROUP_SHIFT_APPLY;
                   GROUP_MUL_RINV; RING_SUM_LMUL; CGROUP_IDEM;
                   CGROUP_IDEM_SUM; RING_MUL_RID; CGROUP_CONST; GROUP_ID;
                   cgroup_counit];
      ASM_SIMP_TAC[CGROUP_CONV; CGROUP_HOPF_VALUES; CGROUP_IDEM_COMPONENT;
                   CGROUP_SHIFT_IN_CARRIER; RING_SUM_LMUL; CGROUP_IDEM;
                   CGROUP_IDEM_SUM; ETA_AX; RING_MUL_RID; CGROUP_CONST;
                   GROUP_ID; cgroup_counit]];
    MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`;
                   `cgroup_ring (r:A ring) (G:K group)`;
                   `cgroup_ring (r:A ring) (G:K group)`;
                   `cgroup_const (r:A ring) (G:K group)`;
                   `cgroup_const (r:A ring) (G:K group)`;
                   `cgroup_const (r:A ring) (G:K group)`] TENSOR_RING3_INJ) THEN
    REWRITE_TAC[CGROUP_CONST] THEN STRIP_TAC THEN
    MATCH_MP_TAC CGROUP_CONV_ASSOC THEN ASM_REWRITE_TAC[]]);;

let CGROUP_POINT_GROUP = prove
 (`!(r:A ring) (G:K group) (w:D ring) u.
        FINITE(group_carrier G) /\ ring_homomorphism(r,w) u /\
        ~(ring_1 w = ring_0 w) /\
        (!x. x IN ring_carrier w /\ ring_mul w x x = x
             ==> x = ring_0 w \/ x = ring_1 w)
        ==> group_isomorphism
             (G,hopf_point_group (r,cgroup_ring r G,w) (cgroup_const r G,u)
                 (cgroup_comul r G,cgroup_counit r G,cgroup_antipode r G))
             (\a. RESTRICTION (ring_carrier(cgroup_ring r G)) (\f. u(f a)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                 `cgroup_const (r:A ring) (G:K group)`; `u:A->D`;
                 `cgroup_comul (r:A ring) (G:K group)`;
                 `cgroup_counit (r:A ring) (G:K group)`;
                 `cgroup_antipode (r:A ring) (G:K group)`]
                   HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_CGROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (u:A->D) c IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> algebra_homomorphism (r,cgroup_ring r G,w) (cgroup_const r G,u)
              (RESTRICTION (ring_carrier(cgroup_ring r G))
                           (\f:K->A. (u:A->D)(f a)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    REWRITE_TAC[CGROUP_CONST] THEN
    UNDISCH_TAC `ring_homomorphism(r,w) (u:A->D)` THEN
    REWRITE_TAC[algebra_homomorphism; ring_homomorphism; cgroup_const;
                cgroup_ring; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE;
                IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_HOPF_POINTS;
                RESTRICTION_IN_EXTENSIONAL] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(cgroup_ring (r:A ring) (G:K group))` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; HOPF_CONV_EXTENSIONAL] THEN
    X_GEN_TAC `f:K->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CGROUP_RING]) THEN
    ASM_SIMP_TAC[CGROUP_CONV; GROUP_MUL; RESTRICTION] THEN
    SUBGOAL_THEN `(u:A->D)((f:K->A)(group_mul (G:K group) a b)) IN
                  ring_carrier w`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier G)
        (\x. if a = x then (u:A->D)((f:K->A)(group_mul (G:K group) x b))
              else ring_0 w)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA_GEN];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; CGROUP_IDEM; CGROUP_SHIFT_IN_CARRIER;
                   CGROUP_SHIFT_APPLY] THEN
      SUBGOAL_THEN `(u:A->D)((f:K->A)(group_mul (G:K group) x b)) IN
                    ring_carrier w`
      ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_MUL_LID;
                    RING_MUL_LZERO]];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_HOPF_POINTS] THEN
    X_GEN_TAC `p:(K->A)->D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:K`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a. a IN group_carrier G
          ==> (p:(K->A)->D)(cgroup_idem r G a) IN ring_carrier w /\
              ring_mul w (p(cgroup_idem r G a)) (p(cgroup_idem r G a)) =
              p(cgroup_idem r G a)`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:K` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `cgroup_ring (r:A ring) (G:K group)` THEN
        ASM_REWRITE_TAC[CGROUP_IDEM];
        MP_TAC(ISPECL [`cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                       `p:(K->A)->D`] RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`cgroup_idem (r:A ring) (G:K group) a`;
                                   `cgroup_idem (r:A ring) (G:K group) a`]) THEN
        REWRITE_TAC[CGROUP_IDEM; CGROUP_IDEM_MUL] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum w (group_carrier G) (\a. (p:(K->A)->D)(cgroup_idem r G a)) =
      ring_1 w`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(p:(K->A)->D)(ring_sum (cgroup_ring r G) (group_carrier G)
                               (cgroup_idem r G))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                       `p:(K->A)->D`] RING_HOMOMORPHISM_SUM) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`cgroup_idem (r:A ring) (G:K group)`;
                                   `group_carrier (G:K group)`]) THEN
        ASM_REWRITE_TAC[CGROUP_IDEM; o_DEF] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
        ASM_SIMP_TAC[CGROUP_IDEM_SUM] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier G /\ (p:(K->A)->D)(cgroup_idem r G a) = ring_1 w`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC
       `?a. a IN group_carrier G /\
            (p:(K->A)->D)(cgroup_idem r G a) = ring_1 w` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum w (group_carrier G) (\a. (p:(K->A)->D)(cgroup_idem r G a)) =
        ring_0 w`
      MP_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN group_carrier G
          ==> (p:(K->A)->D)(cgroup_idem r G b) =
              if b = a then ring_1 w else ring_0 w`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                     `p:(K->A)->D`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`cgroup_idem (r:A ring) (G:K group) b`;
                                 `cgroup_idem (r:A ring) (G:K group) a`]) THEN
      ASM_REWRITE_TAC[CGROUP_IDEM; CGROUP_IDEM_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(cgroup_ring (r:A ring) (G:K group))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `f:K->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CGROUP_RING]) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `f:K->A`] CGROUP_DECOMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                   `p:(K->A)->D`] RING_HOMOMORPHISM_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
                           lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; CGROUP_IDEM; CGROUP_CONST];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN `(u:A->D)((f:K->A) a) IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w (group_carrier (G:K group))
        (\b. if b = a then (u:A->D)((f:K->A) b) else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`cgroup_ring (r:A ring) (G:K group)`; `w:D ring`;
                     `p:(K->A)->D`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; CGROUP_IDEM; CGROUP_CONST]) THEN
      SUBGOAL_THEN `(u:A->D)((f:K->A) b) IN ring_carrier w` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA_GEN]];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `cgroup_idem (r:A ring) (G:K group) a`) THEN
    ASM_SIMP_TAC[RESTRICTION; CGROUP_IDEM] THEN
    ASM_CASES_TAC `b:K = a` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]]);;

(* ------------------------------------------------------------------------- *)
(* Left exactness of 1 -> mu_n -> G_m -> G_m on points (Waterhouse 2.1). A   *)
(* point of G_m, or of mu_n, is determined by its value at x, and the values *)
(* are the units, or the n-th roots of unity (GM_POINTS, MU_POINTS). The map *)
(* on points induced by mu_gm_inclusion is a group monomorphism whose image  *)
(* is the kernel of the map induced by gm_power, u |-> u^n (MU_GM_EXACT).    *)
(* ------------------------------------------------------------------------- *)

let GM_POINTS = prove
 (`!(r:A ring) (w:D ring) (u:A->D).
        ring_homomorphism(r,w) u
        ==> (!q q'. q IN hopf_points (r,gm_ring r,w) (gm_const r,u) /\
                    q' IN hopf_points (r,gm_ring r,w) (gm_const r,u) /\
                    q(gm_var r T) = q'(gm_var r T)
                    ==> q = q') /\
            (!q. q IN hopf_points (r,gm_ring r,w) (gm_const r,u)
                 ==> q(gm_var r T) IN ring_carrier w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`] GM_POINT_GROUP) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `w:D ring`;
                 `gm_const (r:A ring)`; `u:A->D`; `gm_comul (r:A ring)`;
                 `gm_counit (r:A ring)`; `gm_antipode (r:A ring)`]
         HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_GM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:(((bool->num)->A)->bool)->D` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
                `(q:(((bool->num)->A)->bool)->D) (gm_var r T)`) THEN
  ASM_MESON_TAC[]);;

let MU_POINTS = prove
 (`!(r:A ring) (w:D ring) (u:A->D) n.
        ring_homomorphism(r,w) u /\ ~(n = 0)
        ==> (!p p'. p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u) /\
                    p' IN hopf_points (r,mu_ring r n,w) (mu_const r n,u) /\
                    p(mu_var r n) = p'(mu_var r n)
                    ==> p = p') /\
            (!x. x IN ring_carrier w /\ ring_pow w x n = ring_1 w
                 ==> ?p. p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u) /\
                         p(mu_var r n) = x) /\
            (!p. p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u)
                 ==> ring_pow w (p(mu_var r n)) n = ring_1 w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`; `n:num`]
         MU_POINT_GROUP) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `w:D ring`;
                 `mu_const (r:A ring) n`; `u:A->D`; `mu_comul (r:A ring) n`;
                 `mu_counit (r:A ring) n`; `mu_antipode (r:A ring) n`]
         HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_MU] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RING_ROOTS_OF_UNITY_SUBGROUP] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:D` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:D`) THEN MESON_TAC[];
    X_GEN_TAC `p:(((1->num)->A)->bool)->D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(p:(((1->num)->A)->bool)->D) (mu_var r n)`) THEN
    ASM_SMT_TAC[]]);;

let MU_GM_EXACT = prove
 (`!(r:A ring) (w:D ring) (u:A->D) n.
        ring_homomorphism(r,w) u /\ ~(n = 0)
        ==> group_monomorphism
             (hopf_point_group (r,mu_ring r n,w) (mu_const r n,u)
                               (mu_comul r n,mu_counit r n,mu_antipode r n),
              hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                               (gm_comul r,gm_counit r,gm_antipode r))
             (\p. RESTRICTION (ring_carrier(gm_ring r))
                              (p o mu_gm_inclusion r n)) /\
            group_image
             (hopf_point_group (r,mu_ring r n,w) (mu_const r n,u)
                               (mu_comul r n,mu_counit r n,mu_antipode r n),
              hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                               (gm_comul r,gm_counit r,gm_antipode r))
             (\p. RESTRICTION (ring_carrier(gm_ring r))
                              (p o mu_gm_inclusion r n)) =
            group_kernel
             (hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                               (gm_comul r,gm_counit r,gm_antipode r),
              hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                               (gm_comul r,gm_counit r,gm_antipode r))
             (\q. RESTRICTION (ring_carrier(gm_ring r)) (q o gm_power r n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u:A->D)
         ==> RESTRICTION (ring_carrier(gm_ring r)) (p o mu_gm_inclusion r n)
                         (gm_var r T) = p(mu_var r n)) /\
    (!q. q IN hopf_points (r,gm_ring r,w) (gm_const r,u:A->D)
         ==> RESTRICTION (ring_carrier(gm_ring r)) (q o gm_power r n)
                         (gm_var r T) = ring_pow w (q(gm_var r T)) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MU_GM_INCLUSION_POINTS THEN
      MAP_EVERY EXISTS_TAC [`w:D ring`; `u:A->D`];
      MATCH_MP_TAC GM_POWER_POINTS THEN EXISTS_TAC `u:A->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (hopf_point_group (r,mu_ring r n,w) (mu_const r n,u:A->D)
                       (mu_comul r n,mu_counit r n,mu_antipode r n),
      hopf_point_group (r,gm_ring r,w) (gm_const r,u)
                       (gm_comul r,gm_counit r,gm_antipode r))
     (\p. RESTRICTION (ring_carrier(gm_ring r)) (p o mu_gm_inclusion r n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_HOMOMORPHISM_POINTS THEN
    ASM_SIMP_TAC[HOPF_ALGEBRA_MU; HOPF_ALGEBRA_GM; HOPF_HOMOMORPHISM_MU_GM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier(gm_ring r)) ((u:A->D) o gm_counit r) IN
    hopf_points (r,gm_ring r,w) (gm_const r,u)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `hopf_point_group (r,gm_ring r,w) (gm_const r,u:A->D)
                    (gm_comul r,gm_counit r,gm_antipode r)` GROUP_ID) THEN
    MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `w:D ring`;
                   `gm_const (r:A ring)`; `u:A->D`; `gm_comul (r:A ring)`;
                   `gm_counit (r:A ring)`; `gm_antipode (r:A ring)`]
           HOPF_POINT_GROUP) THEN
    ASM_SIMP_TAC[HOPF_ALGEBRA_GM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN hopf_points (r,mu_ring r n,w) (mu_const r n,u)
         ==> RESTRICTION (ring_carrier(gm_ring r))
                         ((p:(((1->num)->A)->bool)->D) o mu_gm_inclusion r n)
             IN hopf_points (r,gm_ring r,w) (gm_const r,u:A->D)) /\
    (!q. q IN hopf_points (r,gm_ring r,w) (gm_const r,u)
         ==> RESTRICTION (ring_carrier(gm_ring r))
                         ((q:(((bool->num)->A)->bool)->D) o gm_power r n)
             IN hopf_points (r,gm_ring r,w) (gm_const r,u))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    REWRITE_TAC[GM_RING] THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THENL
     [MAP_EVERY EXISTS_TAC [`mu_ring (r:A ring) n`; `mu_const (r:A ring) n`];
      MAP_EVERY EXISTS_TAC [`gm_ring (r:A ring)`; `gm_const (r:A ring)`]] THEN
    ASM_SIMP_TAC[MU_GM_INCLUSION; GM_POWER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier(gm_ring r)) ((u:A->D) o gm_counit r)
                (gm_var r T) = ring_1 w`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` GM_RING) THEN
    MP_TAC(ISPEC `r:A ring` GM_HOPF_MAPS) THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`; `n:num`] MU_POINTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`] GM_POINTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm_ring (r:A ring)`; `w:D ring`;
                 `gm_const (r:A ring)`; `u:A->D`; `gm_comul (r:A ring)`;
                 `gm_counit (r:A ring)`; `gm_antipode (r:A ring)`]
         HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `w:D ring`;
                 `mu_const (r:A ring) n`; `u:A->D`; `mu_comul (r:A ring) n`;
                 `mu_counit (r:A ring) n`; `mu_antipode (r:A ring) n`]
         HOPF_POINT_GROUP) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_MU; HOPF_ALGEBRA_GM] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[group_monomorphism; group_image; group_kernel] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(((1->num)->A)->bool)->D`;
                         `p':(((1->num)->A)->bool)->D`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `gm_var (r:A ring) T`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `q:(((bool->num)->A)->bool)->D` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(((1->num)->A)->bool)->D`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_pow w ((q:(((bool->num)->A)->bool)->D) (gm_var r T)) n = ring_1 w`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `gm_var (r:A ring) T`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(q:(((bool->num)->A)->bool)->D) (gm_var r T)`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(((1->num)->A)->bool)->D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:(((1->num)->A)->bool)->D` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Diagonalizable groups (Waterhouse 2.2), I: the ring. For a group G,       *)
(* diag_ring r G is r[X_g]/(X_1 - 1, X_a X_b - X_ab), with generators        *)
(* diag_var r G g: the group algebra r[G] when G is abelian (in general that *)
(* of the abelianization, since the ring is commutative). Algebra maps out   *)
(* of it are given by maps g |-> x g with x 1 = 1 and x a x b = x (ab)       *)
(* (DIAG_RELATIONS, DIAG_LIFT).                                              *)
(* ------------------------------------------------------------------------- *)

let diag_relations = new_definition
 `diag_relations (r:A ring) (G:K group) =
        ring_sub (poly_ring r (group_carrier G)) (poly_var r (group_id G))
                 (ring_1 (poly_ring r (group_carrier G))) INSERT
        {ring_sub (poly_ring r (group_carrier G))
           (ring_mul (poly_ring r (group_carrier G)) (poly_var r a)
                     (poly_var r b))
           (poly_var r (group_mul G a b)) | a,b |
         a IN group_carrier G /\ b IN group_carrier G}`;;

let DIAG_RELATIONS = prove
 (`!(r:A ring) (G:K group) (w:D ring) u x.
        ring_homomorphism(r,w) u /\
        (!g. g IN group_carrier G ==> x g IN ring_carrier w)
        ==> diag_relations r G SUBSET
            ring_carrier(poly_ring r (group_carrier G)) /\
            ((!p. p IN diag_relations r G
                  ==> poly_extend (r,w) u x p = ring_0 w) <=>
             x(group_id G) = ring_1 w /\
             !a b. a IN group_carrier G /\ b IN group_carrier G
                   ==> ring_mul w (x a) (x b) = x(group_mul G a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `group_carrier(G:K group)`;
                 `u:A->D`; `x:K->D`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[diag_relations; INSERT_SUBSET; FORALL_IN_INSERT; SUBSET;
              FORALL_IN_GSPEC] THEN
  SIMP_TAC[RING_SUB; RING_MUL; RING_1; POLY_VAR; GROUP_ID; GROUP_MUL] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_1 th;
    RING_MUL; RING_1; POLY_VAR; POLY_EXTEND_VAR; GROUP_ID; GROUP_MUL]) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_1; GROUP_ID; GROUP_MUL]);;

let diag_ring = new_definition
 `diag_ring (r:A ring) (G:K group) =
        poly_quotient r (group_carrier G) (diag_relations r G)`;;

let diag_const = new_definition
 `diag_const (r:A ring) (G:K group) =
        poly_quotient_const r (group_carrier G) (diag_relations r G)`;;

let diag_var = new_definition
 `diag_var (r:A ring) (G:K group) =
        poly_quotient_var r (group_carrier G) (diag_relations r G)`;;

let DIAG_RING = prove
 (`!(r:A ring) (G:K group).
        ring_homomorphism(r,diag_ring r G) (diag_const r G) /\
        (!g. g IN group_carrier G
             ==> diag_var r G g IN ring_carrier(diag_ring r G)) /\
        diag_var r G (group_id G) = ring_1(diag_ring r G) /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> ring_mul (diag_ring r G) (diag_var r G a) (diag_var r G b) =
                   diag_var r G (group_mul G a b)) /\
        ring_carrier(subring_generated (diag_ring r G)
          (IMAGE (diag_const r G) (ring_carrier r) UNION
           IMAGE (diag_var r G) (group_carrier G))) =
        ring_carrier(diag_ring r G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diag_ring; diag_const; diag_var] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                 `diag_relations (r:A ring) (G:K group)`] POLY_QUOTIENT) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `poly_quotient (r:A ring) (group_carrier G) (diag_relations r (G:K group))`;
    `poly_quotient_const (r:A ring) (group_carrier G)
                         (diag_relations r (G:K group))`;
    `poly_quotient_var (r:A ring) (group_carrier G)
                       (diag_relations r (G:K group))`] DIAG_RELATIONS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[POLY_QUOTIENT_RELATION];
    SIMP_TAC[]]);;

let DIAG_LIFT = prove
 (`!(r:A ring) (G:K group) (w:D ring) u x.
        ring_homomorphism(r,w) u /\
        (!g. g IN group_carrier G ==> x g IN ring_carrier w) /\
        x(group_id G) = ring_1 w /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G
               ==> ring_mul w (x a) (x b) = x(group_mul G a b))
        ==> algebra_homomorphism (r,diag_ring r G,w) (diag_const r G,u)
              (poly_quotient_lift (r,w) (group_carrier G) (diag_relations r G)
                                  u x) /\
            !g. g IN group_carrier G
                ==> poly_quotient_lift (r,w) (group_carrier G)
                      (diag_relations r G) u x (diag_var r G g) = x g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `group_carrier(G:K group)`;
                 `diag_relations (r:A ring) (G:K group)`; `u:A->D`; `x:K->D`]
         POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `w:D ring`; `u:A->D`; `x:K->D`]
         DIAG_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[diag_ring; diag_const; diag_var] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Diagonalizable groups, II: the Hopf algebra D(G), with every X_g          *)
(* grouplike, e X_g = 1 and i X_g = X_(g^-1) (HOPF_ALGEBRA_DIAG). Its points *)
(* in w are the characters of G with values in the units of w:               *)
(* p |-> (g |-> p X_g) is an isomorphism onto the subgroup of homomorphisms  *)
(* in the product group (DIAG_POINT_GROUP).                                  *)
(* ------------------------------------------------------------------------- *)

let diag_comul = new_definition
 `diag_comul (r:A ring) (G:K group) =
        poly_quotient_lift
          (r,tensor_ring (r,diag_ring r G,diag_ring r G)
                         (diag_const r G,diag_const r G))
          (group_carrier G) (diag_relations r G)
          (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
                           (diag_const r G,diag_const r G) o diag_const r G)
          (\g. ring_mul (tensor_ring (r,diag_ring r G,diag_ring r G)
                                     (diag_const r G,diag_const r G))
                 (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
                                  (diag_const r G,diag_const r G)
                                  (diag_var r G g))
                 (tensor_ring_inr (r,diag_ring r G,diag_ring r G)
                                  (diag_const r G,diag_const r G)
                                  (diag_var r G g)))`;;

let diag_counit = new_definition
 `diag_counit (r:A ring) (G:K group) =
        poly_quotient_lift (r,r) (group_carrier G) (diag_relations r G)
                           (\x. x) (\g. ring_1 r)`;;

let diag_antipode = new_definition
 `diag_antipode (r:A ring) (G:K group) =
        poly_quotient_lift (r,diag_ring r G) (group_carrier G)
                           (diag_relations r G) (diag_const r G)
                           (\g. diag_var r G (group_inv G g))`;;

let DIAG_HOPF_MAPS = prove
 (`!(r:A ring) (G:K group).
        algebra_homomorphism
         (r,diag_ring r G,tensor_ring (r,diag_ring r G,diag_ring r G)
          (diag_const r G,diag_const r G))
         (diag_const r G,
          tensor_ring_inl (r,diag_ring r G,diag_ring r G)
                          (diag_const r G,diag_const r G) o diag_const r G)
         (diag_comul r G) /\
        algebra_homomorphism (r,diag_ring r G,r) (diag_const r G,(\x. x))
                             (diag_counit r G) /\
        algebra_homomorphism (r,diag_ring r G,diag_ring r G)
                             (diag_const r G,diag_const r G)
                             (diag_antipode r G) /\
        (!g. g IN group_carrier G
             ==> diag_comul r G (diag_var r G g) =
                 ring_mul (tensor_ring (r,diag_ring r G,diag_ring r G)
                                       (diag_const r G,diag_const r G))
                  (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
                                   (diag_const r G,diag_const r G)
                                   (diag_var r G g))
                  (tensor_ring_inr (r,diag_ring r G,diag_ring r G)
                                   (diag_const r G,diag_const r G)
                                   (diag_var r G g)) /\
                 diag_counit r G (diag_var r G g) = ring_1 r /\
                 diag_antipode r G (diag_var r G g) =
                 diag_var r G (group_inv G g))`,
  REPEAT GEN_TAC THEN MP_TAC(ISPECL [`r:A ring`; `G:K group`] DIAG_RING) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(diag_ring r G,tensor_ring (r,diag_ring r G,diag_ring r G)
                      (diag_const r G,diag_const (r:A ring) (G:K group)))
    (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
     (diag_const r G,diag_const r G)) /\
    ring_homomorphism(diag_ring r G,tensor_ring (r,diag_ring r G,diag_ring r G)
                      (diag_const r G,diag_const r G))
      (tensor_ring_inr (r,diag_ring r G,diag_ring r G)
       (diag_const r G,diag_const r G)) /\
    ring_homomorphism(r,tensor_ring (r,diag_ring r G,diag_ring r G)
                      (diag_const r G,diag_const r G))
      (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
       (diag_const r G,diag_const r G) o diag_const r G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `diag_ring (r:A ring) (G:K group)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> tensor_ring_inl (r,diag_ring r G,diag_ring r G)
              (diag_const r G,diag_const (r:A ring) (G:K group))
              (diag_var r G g) IN
            ring_carrier(tensor_ring (r,diag_ring r G,diag_ring r G)
                                     (diag_const r G,diag_const r G)) /\
            tensor_ring_inr (r,diag_ring r G,diag_ring r G)
              (diag_const r G,diag_const r G) (diag_var r G g) IN
            ring_carrier(tensor_ring (r,diag_ring r G,diag_ring r G)
                                     (diag_const r G,diag_const r G))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `diag_ring (r:A ring) (G:K group)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `tensor_ring (r,diag_ring r G,diag_ring r G)
                 (diag_const r G,diag_const (r:A ring) (G:K group))`;
    `tensor_ring_inl (r,diag_ring r G,diag_ring r G)
       (diag_const r G,diag_const (r:A ring) (G:K group)) o diag_const r G`;
    `\g. ring_mul (tensor_ring (r,diag_ring r G,diag_ring r G)
                               (diag_const r G,diag_const r G))
           (tensor_ring_inl (r,diag_ring r G,diag_ring r G)
                            (diag_const r G,diag_const r G)
                            (diag_var r G g))
           (tensor_ring_inr (r,diag_ring r G,diag_ring r G)
                            (diag_const r G,diag_const r G)
                            (diag_var (r:A ring) (G:K group) g))`]
   DIAG_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; TENSOR_RING_MUL_INL_INR_MUL; GROUP_ID] THEN
    ASSUM_LIST(fun thl ->
      SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_1) thl)) THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    REWRITE_TAC[GSYM diag_comul] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `r:A ring`; `\x:A. x`;
                 `\g:K. ring_1 (r:A ring)`] DIAG_LIFT) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_ID; RING_1; RING_MUL_LID];
    REWRITE_TAC[GSYM diag_counit] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `diag_ring (r:A ring) (G:K group)`;
                 `diag_const (r:A ring) (G:K group)`;
                 `\g. diag_var (r:A ring) (G:K group) (group_inv G g)`]
         DIAG_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_INV_ID] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (diag_ring r G) (diag_var r G (group_inv G (a:K)))
               (diag_var (r:A ring) G (group_inv G b))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_INV];
      TRANS_TAC EQ_TRANS
       `ring_mul (diag_ring r G) (diag_var r G (group_inv G (b:K)))
                 (diag_var (r:A ring) G (group_inv G a))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_INV]]];
    REWRITE_TAC[GSYM diag_antipode] THEN STRIP_TAC] THEN
  ASM_SIMP_TAC[]);;

let HOPF_ALGEBRA_DIAG = prove
 (`!(r:A ring) (G:K group).
        hopf_algebra (r,diag_ring r G) (diag_const r G)
                     (diag_comul r G,diag_counit r G,diag_antipode r G)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HOPF_ALGEBRA_GENERATORS THEN
  EXISTS_TAC `IMAGE (diag_var (r:A ring) (G:K group)) (group_carrier G)` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] DIAG_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] DIAG_HOPF_MAPS) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `diag_ring (r:A ring) (G:K group)`;
                 `diag_ring (r:A ring) (G:K group)`;
                 `diag_ring (r:A ring) (G:K group)`;
                 `diag_const (r:A ring) (G:K group)`;
                 `diag_const (r:A ring) (G:K group)`;
                 `diag_const (r:A ring) (G:K group)`] TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,diag_ring r G,diag_ring r G)
      (diag_const r G,diag_const r G)
      (diag_const (r:A ring) (G:K group) o diag_counit r G) /\
    algebra_homomorphism (r,diag_ring r G,diag_ring r G)
      (diag_const r G,diag_const r G) (\x:(((K->num)->A)->bool). x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> tensor_ring3_inj1 (r,diag_ring r G,diag_ring r G,diag_ring r G)
              (diag_const r G,diag_const r G,diag_const (r:A ring) (G:K group))
              (diag_var r G a) IN
            ring_carrier(tensor_ring3 (r,diag_ring r G,diag_ring r G,
                                         diag_ring r G)
                         (diag_const r G,diag_const r G,diag_const r G)) /\
            tensor_ring3_inj2 (r,diag_ring r G,diag_ring r G,diag_ring r G)
              (diag_const r G,diag_const r G,diag_const r G)
              (diag_var r G a) IN
            ring_carrier(tensor_ring3 (r,diag_ring r G,diag_ring r G,
                                         diag_ring r G)
                         (diag_const r G,diag_const r G,diag_const r G)) /\
            tensor_ring3_inj3 (r,diag_ring r G,diag_ring r G,diag_ring r G)
              (diag_const r G,diag_const r G,diag_const r G)
              (diag_var r G a) IN
            ring_carrier(tensor_ring3 (r,diag_ring r G,diag_ring r G,
                                         diag_ring r G)
                         (diag_const r G,diag_const r G,diag_const r G))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `diag_ring (r:A ring) (G:K group)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_GROUPLIKE; HOPF_CONV; o_THM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
               (CONJUNCT1(SPECL [`r:A ring`; `G:K group`] DIAG_RING));
               RING_MUL_LID; RING_MUL_RID; RING_MUL_ASSOC; RING_MUL;
               GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV]);;

let DIAG_POINT_GROUP = prove
 (`!(r:A ring) (G:K group) (w:D ring) u.
        ring_homomorphism(r,w) u
        ==> group_isomorphism
             (hopf_point_group (r,diag_ring r G,w) (diag_const r G,u)
                (diag_comul r G,diag_counit r G,diag_antipode r G),
              subgroup_generated
               (product_group (group_carrier G) (\g. unit_group w))
               {x | x IN EXTENSIONAL (group_carrier G) /\
                    group_homomorphism (G,unit_group w) x})
             (\p. RESTRICTION (group_carrier G) (\g. p(diag_var r G g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `diag_ring (r:A ring) (G:K group)`; `w:D ring`;
                 `diag_const (r:A ring) (G:K group)`; `u:A->D`;
                 `diag_comul (r:A ring) (G:K group)`;
                 `diag_counit (r:A ring) (G:K group)`;
                 `diag_antipode (r:A ring) (G:K group)`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[HOPF_ALGEBRA_DIAG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] DIAG_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`] DIAG_HOPF_MAPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. algebra_homomorphism (r,diag_ring r G,w) (diag_const r G,u) p
        ==> group_homomorphism (G,unit_group w)
              (RESTRICTION (group_carrier G)
                 (\g. (p:(((K->num)->A)->bool)->D) (diag_var r G g)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!g. g IN group_carrier G
           ==> (p:(((K->num)->A)->bool)->D) (diag_var r G g) IN
               ring_carrier w) /\
      (!a b. a IN group_carrier G /\ b IN group_carrier G
             ==> ring_mul w (p (diag_var r G a)) (p (diag_var r G b)) =
                 p (diag_var r G (group_mul G a b))) /\
      p (diag_var r G (group_id G)) = ring_1 w`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `diag_ring (r:A ring) (G:K group)` THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]);
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
    ASM_SIMP_TAC[] THEN
    EXISTS_TAC `(p:(((K->num)->A)->bool)->D)
                (diag_var r G (group_inv G g))` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN EXTENSIONAL (group_carrier G) /\
         group_homomorphism (G,unit_group w) x} =
    group_image
     (hopf_point_group (r,diag_ring r G,w) (diag_const r G,u)
        (diag_comul r G,diag_counit r G,diag_antipode r G),
      product_group (group_carrier G) (\g. unit_group w))
     (\p. RESTRICTION (group_carrier G)
            (\g. (p:(((K->num)->A)->bool)->D) (diag_var r G g)))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[group_image] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_HOPF_POINTS] THEN
    X_GEN_TAC `x:K->D` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `w:D ring`; `u:A->D`;
                     `x:K->D`] DIAG_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `group_homomorphism (G,unit_group w) (x:K->D)` THEN
        REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM] THEN
        MESON_TAC[RING_UNIT_IN_CARRIER];
        STRIP_TAC] THEN
      EXISTS_TAC `RESTRICTION (ring_carrier(diag_ring r G))
                   (poly_quotient_lift (r,w) (group_carrier G)
                      (diag_relations r G) (u:A->D) (x:K->D))` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                   ALGEBRA_HOMOMORPHISM_RESTRICTION] THEN
      TRANS_TAC EQ_TRANS `RESTRICTION (group_carrier G) (x:K->D)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION]];
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL]];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE; group_monomorphism] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_HOPF_POINTS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:(((K->num)->A)->bool)->D` THEN STRIP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:(((K->num)->A)->bool)->D`) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`p:(((K->num)->A)->bool)->D`;
                           `q:(((K->num)->A)->bool)->D`] THEN
      STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; UNIT_GROUP] THEN
      MATCH_MP_TAC HOPF_CONV_GROUPLIKE THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:(((K->num)->A)->bool)->D`;
                         `q:(((K->num)->A)->bool)->D`] THEN
    REWRITE_TAC[IN_HOPF_POINTS] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(diag_ring (r:A ring) (G:K group))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `w:D ring`; `diag_const (r:A ring) (G:K group)`; `u:A->D`;
      `IMAGE (diag_var (r:A ring) (G:K group)) (group_carrier G)`] THEN
    ASM_REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:K` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:K`) THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* mu_n = D(Z/n) as Hopf algebras (Waterhouse 2.2), with Z/n =               *)
(* integer_mod_group n. In mu_ring r n, x^m = x^(m MOD n) (MU_POW_MOD); in   *)
(* D(Z/n), X_1^k = X_(k rem n) (DIAG_ZMOD_POW). The map mu_diag r n,         *)
(* x |-> X_1, is an algebra isomorphism, with inverse diag_mu r n,           *)
(* X_k |-> x^k, and a Hopf map (MU_DIAG).                                    *)
(* ------------------------------------------------------------------------- *)

let MU_POW_MOD = prove
 (`!(r:A ring) n m.
        ~(n = 0)
        ==> ring_pow (mu_ring r n) (mu_var r n) m =
            ring_pow (mu_ring r n) (mu_var r n) (m MOD n)`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [ONCE_REWRITE_RULE[MULT_SYM] (CONJUNCT1 th)]) THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_MUL_LID;
               RING_POW]);;

let DIAG_ZMOD_POW = prove
 (`!(r:A ring) n k.
        ~(n = 0)
        ==> ring_pow (diag_ring r (integer_mod_group n))
                     (diag_var r (integer_mod_group n) (&1 rem &n)) k =
            diag_var r (integer_mod_group n) (&k rem &n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_group n`] DIAG_RING) THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; LT_NZ; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. &0 <= &m rem &n /\ &m rem &n < &n` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_REM; INT_POS; INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[DIVISION];
    ALL_TAC] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ring_pow; INT_OF_NUM_REM; MOD_0];
    ASM_SIMP_TAC[ring_pow; INT_ADD_REM] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]);;

let mu_diag = new_definition
 `mu_diag (r:A ring) n =
        poly_quotient_lift (r,diag_ring r (integer_mod_group n)) (:1)
          {mu_relation r n} (diag_const r (integer_mod_group n))
          (\i. diag_var r (integer_mod_group n) (&1 rem &n))`;;

let diag_mu = new_definition
 `diag_mu (r:A ring) n =
        poly_quotient_lift (r,mu_ring r n)
          (group_carrier(integer_mod_group n))
          (diag_relations r (integer_mod_group n)) (mu_const r n)
          (\k. ring_pow (mu_ring r n) (mu_var r n) (num_of_int k))`;;

let MU_DIAG = prove
 (`!(r:A ring) n.
        ~(n = 0)
        ==> algebra_isomorphism
             (r,mu_ring r n,diag_ring r (integer_mod_group n))
             (mu_const r n,diag_const r (integer_mod_group n))
             (mu_diag r n) /\
            hopf_homomorphism
             (r,mu_ring r n,diag_ring r (integer_mod_group n))
             (mu_const r n,diag_const r (integer_mod_group n))
             (mu_comul r n,diag_comul r (integer_mod_group n))
             (mu_diag r n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_RING) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] MU_HOPF_MAPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_group n`] DIAG_RING) THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; LT_NZ; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_group n`] DIAG_HOPF_MAPS) THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; LT_NZ; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &1 rem &n /\ &1 rem &n < &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_REM; INT_POS; INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[DIVISION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `diag_ring (r:A ring) (integer_mod_group n)`;
                 `(:1)`; `{mu_relation (r:A ring) n}`;
                 `diag_const (r:A ring) (integer_mod_group n)`;
                 `\i:1. diag_var (r:A ring) (integer_mod_group n) (&1 rem &n)`]
         POLY_QUOTIENT_LIFT) THEN
  REWRITE_TAC[GSYM mu_ring; GSYM mu_const; GSYM mu_diag; IN_UNIV;
              SING_SUBSET; MU_RELATION_IN_CARRIER; IN_SING;
              FORALL_UNWIND_THM2; FORALL_ONE_THM; GSYM mu_var] THEN
  ASM_SIMP_TAC[MU_RELATION; DIAG_ZMOD_POW; INT_REM_REFL;
               RING_SUB_REFL; RING_1] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_group n`; `mu_ring (r:A ring) n`;
                 `mu_const (r:A ring) n`;
                 `\k. ring_pow (mu_ring (r:A ring) n) (mu_var r n)
                               (num_of_int k)`] DIAG_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGER_MOD_GROUP; LT_NZ; IN_ELIM_THM;
                 NUM_OF_INT_OF_NUM; ring_pow] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `a:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `b:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN MATCH_MP_TAC MU_POW_MOD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM diag_mu] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LT_NZ; IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,mu_ring r n,mu_ring r n) (mu_const r n,mu_const r n)
      (diag_mu r n o mu_diag (r:A ring) n) /\
    algebra_homomorphism (r,diag_ring r (integer_mod_group n),
                          diag_ring r (integer_mod_group n))
      (diag_const r (integer_mod_group n),diag_const r (integer_mod_group n))
      (mu_diag r n o diag_mu (r:A ring) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THENL
     [MAP_EVERY EXISTS_TAC
       [`diag_ring (r:A ring) (integer_mod_group n)`;
        `diag_const (r:A ring) (integer_mod_group n)`];
      MAP_EVERY EXISTS_TAC
        [`mu_ring (r:A ring) n`; `mu_const (r:A ring) n`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(mu_ring r n)
         ==> (diag_mu r n o mu_diag (r:A ring) n) x = (\x. x) x) /\
    (!y. y IN ring_carrier(diag_ring r (integer_mod_group n))
         ==> (mu_diag r n o diag_mu (r:A ring) n) y = (\x. x) y)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `mu_ring (r:A ring) n`; `mu_ring (r:A ring) n`;
        `mu_const (r:A ring) n`; `mu_const (r:A ring) n`;
        `{mu_var (r:A ring) n}`; `diag_mu r n o mu_diag (r:A ring) n`;
        `\x:((1->num)->A)->bool. x`] ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID; IN_SING] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_UNWIND_THM2; o_THM] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
      ONCE_REWRITE_TAC[GSYM(MATCH_MP MU_POW_MOD (ASSUME `~(n = 0)`))] THEN
      ASM_SIMP_TAC[RING_POW_1];
      MP_TAC(ISPECL
       [`r:A ring`; `diag_ring (r:A ring) (integer_mod_group n)`;
        `diag_ring (r:A ring) (integer_mod_group n)`;
        `diag_const (r:A ring) (integer_mod_group n)`;
        `diag_const (r:A ring) (integer_mod_group n)`;
        `IMAGE (diag_var (r:A ring) (integer_mod_group n))
               {m | &0 <= m /\ m < &n}`;
        `mu_diag r n o diag_mu (r:A ring) n`;
        `\x:((int->num)->A)->bool. x`] ALGEBRA_HOMOMORPHISMS_EQ_GENERATORS) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `k:int` THEN STRIP_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                           check (is_conj o concl))) THEN
      ASSUM_LIST(fun thl -> ASM_SIMP_TAC
       (mapfilter (MATCH_MP RING_HOMOMORPHISM_POW) thl)) THEN
      ASM_SIMP_TAC[DIAG_ZMOD_POW; INT_OF_NUM_OF_INT] THEN AP_TERM_TAC THEN
      REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM] THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_THM] THEN STRIP_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `diag_mu (r:A ring) n` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HOPF_HOMOMORPHISM_GENERATORS THEN
  EXISTS_TAC `{mu_var (r:A ring) n}` THEN
  ASM_REWRITE_TAC[IN_SING; IMP_CONJ; FORALL_UNWIND_THM2] THEN
  MP_TAC(ISPECL [`r:A ring`; `mu_ring (r:A ring) n`; `mu_ring (r:A ring) n`;
                 `diag_ring (r:A ring) (integer_mod_group n)`;
                 `diag_ring (r:A ring) (integer_mod_group n)`;
                 `mu_const (r:A ring) n`; `mu_const (r:A ring) n`;
                 `diag_const (r:A ring) (integer_mod_group n)`;
                 `diag_const (r:A ring) (integer_mod_group n)`;
                 `mu_diag (r:A ring) n`; `mu_diag (r:A ring) n`]
         TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                       check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
    ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                             (mu_const r n,mu_const (r:A ring) n)) /\
    tensor_ring_inr (r,mu_ring r n,mu_ring r n)
      (mu_const r n,mu_const (r:A ring) n) (mu_var r n) IN
    ring_carrier(tensor_ring (r,mu_ring r n,mu_ring r n)
                             (mu_const r n,mu_const (r:A ring) n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `mu_ring (r:A ring) n` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl)));;

(* ------------------------------------------------------------------------- *)
(* Base change of Hopf algebras, finite flat group schemes, and the          *)
(* characteristic-0 theorem. For a Hopf algebra s over r and an r-algebra w, *)
(* the tensor product s (x)_r w is a Hopf algebra over w through             *)
(* tensor_ring_inr, and its points in a w-algebra z are those of s in z      *)
(* viewed as an r-algebra, with the same group structure (Waterhouse 1.6). A *)
(* finite flat group scheme is a Hopf algebra that is finite and flat over   *)
(* r; when it is free its order is the module_dimension, which base change   *)
(* preserves, and over a PID it is always free. Over a field of              *)
(* characteristic 0 the augmentation ideal of a finite Hopf algebra is       *)
(* idempotent (Waterhouse 11.4), through the derivations of s given by       *)
(* convolution in the dual numbers; with the translations by points, which   *)
(* are ring automorphisms, this carries over to every maximal ideal that is  *)
(* the kernel of a point. Over an algebraically closed field of              *)
(* characteristic 0 a finite Hopf algebra is therefore reduced, and its      *)
(* number of points is its rank; by base change the same holds over any      *)
(* field of characteristic 0, counting the points in an algebraically closed *)
(* extension (Waterhouse 6.4 and 11.4).                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The structure maps of the base change. With s_w = s (x)_r w, the          *)
(* comultiplication is tensor_ring_base_change o (d (x) 1), the counit is [u *)
(* o e, 1] and the antipode is i (x) 1; on inl they are d, u o e and i       *)
(* transported, and they are w-algebra maps. The map tensor_ring_base_change *)
(* is in algebras.ml.                                                        *)
(* ------------------------------------------------------------------------- *)

let base_change_comul = new_definition
 `base_change_comul (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D)
                    (d:B->(B#B->A)->bool) =
        tensor_ring_base_change (r,s,s,w) (h,h,u) o
        tensor_ring_map (r,s,w,tensor_ring (r,s,s) (h,h),w)
                        (h,u,tensor_ring_inl (r,s,s) (h,h) o h,u)
                        (d,(\x. x))`;;

let base_change_counit = new_definition
 `base_change_counit (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D) (e:B->A) =
        tensor_ring_lift (r,s,w,w) (h,u,u) (u o e,(\x. x))`;;

let base_change_antipode = new_definition
 `base_change_antipode (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D)
                       (i:B->B) =
        tensor_ring_map (r,s,w,s,w) (h,u,h,u) (i,(\x. x))`;;

let BASE_CHANGE_COMUL = prove
 (`!r s w (h:A->B) (u:A->D) d.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d
        ==> algebra_homomorphism
             (w,tensor_ring (r,s,w) (h,u),
              tensor_ring (w,tensor_ring (r,s,w) (h,u),
                             tensor_ring (r,s,w) (h,u))
                            (tensor_ring_inr (r,s,w) (h,u),
                             tensor_ring_inr (r,s,w) (h,u)))
             (tensor_ring_inr (r,s,w) (h,u),
              tensor_ring_inl (w,tensor_ring (r,s,w) (h,u),
                                 tensor_ring (r,s,w) (h,u))
                              (tensor_ring_inr (r,s,w) (h,u),
                               tensor_ring_inr (r,s,w) (h,u)) o
              tensor_ring_inr (r,s,w) (h,u))
             (base_change_comul (r,s,w) (h,u) d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[base_change_comul] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_ring (r,tensor_ring (r,s,s) (h,h),w)
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h,u:A->D)`;
    `tensor_ring_inr (r,tensor_ring (r,s,s) (h,h),w)
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h,u:A->D)`] THEN
  ASM_SIMP_TAC[TENSOR_RING_BASE_CHANGE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `w:D ring`;
    `h:A->B`; `u:A->D`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`;
    `u:A->D`; `d:B->(B#B->A)->bool`; `\x:D. x`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  SIMP_TAC[algebra_homomorphism]);;

let BASE_CHANGE_COUNIT = prove
 (`!r s w (h:A->B) (u:A->D) e.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,r) (h,(\x. x)) e
        ==> algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),w)
             (tensor_ring_inr (r,s,w) (h,u),(\x. x))
             (base_change_counit (r,s,w) (h,u) e) /\
            (!x. x IN ring_carrier s
                 ==> base_change_counit (r,s,w) (h,u) e
                      (tensor_ring_inl (r,s,w) (h,u) x) = u(e x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_counit] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`; `w:D ring`; `h:A->B`; `u:A->D`;
    `\x:D. x`; `(u:A->D) o (e:B->A)`] TENSOR_RING_LIFT_BASE_CHANGE) THEN
  SUBGOAL_THEN `(\x:D. x) o (u:A->D) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP]);;

let BASE_CHANGE_ANTIPODE = prove
 (`!r s w (h:A->B) (u:A->D) i.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,s) (h,h) i
        ==> algebra_homomorphism
             (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
             (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u))
             (base_change_antipode (r,s,w) (h,u) i) /\
            (!x. x IN ring_carrier s
                 ==> base_change_antipode (r,s,w) (h,u) i
                      (tensor_ring_inl (r,s,w) (h,u) x) =
                     tensor_ring_inl (r,s,w) (h,u) (i x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_antipode] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`; `s:B ring`; `w:D ring`;
    `h:A->B`; `u:A->D`; `h:A->B`; `u:A->D`; `i:B->B`; `\x:D. x`]
   TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  SIMP_TAC[algebra_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Convolution commutes with base change: for w-algebra maps p, q from s_w   *)
(* to z, (p * q) o inl = (p o inl) * (q o inl) (HOPF_CONV_BASE_CHANGE).      *)
(* Since maps out of s_w are fixed by their values on inl and inr, an        *)
(* identity of convolutions over w reduces to one over r                     *)
(* (HOPF_CONV_BASE_CHANGE_UNIQUE and _ENDO), and associativity carries over  *)
(* (HOPF_CONV_BASE_CHANGE_ASSOC).                                            *)
(* ------------------------------------------------------------------------- *)

let HOPF_CONV_BASE_CHANGE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) d p q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) p /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) q
        ==> !x. x IN ring_carrier s
                ==> hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                              (tensor_ring_inr (r,s,w) (h,u),v)
                              (base_change_comul (r,s,w) (h,u) d) p q
                              (tensor_ring_inl (r,s,w) (h,u) x) =
                    hopf_conv (r,s,z) (h,v o u) d
                              (p o tensor_ring_inl (r,s,w) (h,u))
                              (q o tensor_ring_inl (r,s,w) (h,u)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)) /\
    ring_homomorphism(s,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
                 RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(w:D ring,z:E ring) v` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`w:D ring`; `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
      `z:E ring`; `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
      `v:D->E`; `p:((B#D->A)->bool)->E`]
     RING_HOMOMORPHISM_ALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`; `z:E ring`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`; `v:D->E`;
    `p:((B#D->A)->bool)->E`; `q:((B#D->A)->bool)->E`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC(CONJUNCT1(REWRITE_RULE[algebra_homomorphism] th)))
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:D ring`;
                 `h:A->B`; `h:A->B`; `u:A->D`] TENSOR_RING_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC(CONJUNCT1(REWRITE_RULE[algebra_homomorphism] th)))
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `w:D ring`;
    `h:A->B`; `u:A->D`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`;
    `u:A->D`; `d:B->(B#B->A)->bool`; `\x:D. x`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
      (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `z:E ring`; `h:A->B`; `h:A->B`;
    `(v:D->E) o (u:A->D)`;
    `(p:((B#D->A)->bool)->E) o tensor_ring_inl (r:A ring,s:B ring,w:D ring)
                                                (h,u)`;
    `(q:((B#D->A)->bool)->E) o tensor_ring_inl (r:A ring,s:B ring,w:D ring)
                                                (h,u)`;
    `tensor_ring_lift (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u),
                       z:E ring)
       (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u),
        tensor_ring_inr (r,s,w) (h,u),v:D->E)
       (p:((B#D->A)->bool)->E,q) o
     tensor_ring_base_change (r,s,s,w) (h,h,u) o
     tensor_ring_inl (r,tensor_ring (r,s,s) (h,h),w)
                     (tensor_ring_inl (r,s,s) (h,h) o h,u)`]
   TENSOR_RING_LIFT_UNIQUE) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_ring (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
          (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u),
           tensor_ring_inr (r,s,w) (h,u))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_ring (r,tensor_ring (r,s,s) (h,h),w)
          (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h,u:A->D)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_THM] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u) x IN
    ring_carrier(tensor_ring (r,s,w) (h,u)) /\
    (d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hopf_conv; RESTRICTION; o_THM; base_change_comul]);;

let HOPF_CONV_BASE_CHANGE_UNIQUE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) d p q g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) p /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) q /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) g /\
        (!x. x IN ring_carrier s
             ==> g(tensor_ring_inl (r,s,w) (h,u) x) =
                 hopf_conv (r,s,z) (h,v o u) d
                           (p o tensor_ring_inl (r,s,w) (h,u))
                           (q o tensor_ring_inl (r,s,w) (h,u)) x)
        ==> !y. y IN ring_carrier(tensor_ring (r,s,w) (h,u))
                ==> hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                              (tensor_ring_inr (r,s,w) (h,u),v)
                              (base_change_comul (r,s,w) (h,u) d) p q y =
                    g y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `w:D ring`; `z:E ring`; `h:A->B`; `u:A->D`;
    `v:D->E`; `d:B->(B#B->A)->bool`; `p:((B#D->A)->bool)->E`;
    `q:((B#D->A)->bool)->E`] HOPF_CONV_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `z:E ring`; `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
    `v:D->E`; `base_change_comul (r:A ring,s:B ring,w:D ring) (h,u) d`;
    `p:((B#D->A)->bool)->E`; `q:((B#D->A)->bool)->E`] HOPF_CONV) THEN
  ASM_SIMP_TAC[BASE_CHANGE_COMUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `z:E ring` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let HOPF_CONV_BASE_CHANGE_ENDO = prove
 (`!r s w (h:A->B) (u:A->D) d a b c p q g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        algebra_homomorphism (r,s,s) (h,h) a /\
        algebra_homomorphism (r,s,s) (h,h) b /\
        algebra_homomorphism
         (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
         (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u)) p /\
        algebra_homomorphism
         (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
         (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u)) q /\
        algebra_homomorphism
         (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
         (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u)) g /\
        (!x. x IN ring_carrier s
             ==> p(tensor_ring_inl (r,s,w) (h,u) x) =
                 tensor_ring_inl (r,s,w) (h,u) (a x)) /\
        (!x. x IN ring_carrier s
             ==> q(tensor_ring_inl (r,s,w) (h,u) x) =
                 tensor_ring_inl (r,s,w) (h,u) (b x)) /\
        (!x. x IN ring_carrier s
             ==> g(tensor_ring_inl (r,s,w) (h,u) x) =
                 tensor_ring_inl (r,s,w) (h,u) (c x)) /\
        (!x. x IN ring_carrier s ==> hopf_conv (r,s,s) (h,h) d a b x = c x)
        ==> !y. y IN ring_carrier(tensor_ring (r,s,w) (h,u))
                ==> hopf_conv
                     (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
                     (tensor_ring_inr (r,s,w) (h,u),
                      tensor_ring_inr (r,s,w) (h,u))
                     (base_change_comul (r,s,w) (h,u) d) p q y =
                    g y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HOPF_CONV_BASE_CHANGE_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`; `h:A->B`; `h:A->B`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o (u:A->D)`;
    `d:B->(B#B->A)->bool`; `a:B->B`; `b:B->B`;
    `tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u)`;
    `(p:((B#D->A)->bool)->(B#D->A)->bool) o
     tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u)`;
    `(q:((B#D->A)->bool)->(B#D->A)->bool) o
     tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u)`]
   HOPF_CONV_COMPOSE_EQ) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT; o_THM]);;

let HOPF_CONV_BASE_CHANGE_ASSOC = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) d e i a b c.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) a /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) b /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) c
        ==> !y. y IN ring_carrier(tensor_ring (r,s,w) (h,u))
                ==> hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                       (tensor_ring_inr (r,s,w) (h,u),v)
                       (base_change_comul (r,s,w) (h,u) d)
                       (hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                          (tensor_ring_inr (r,s,w) (h,u),v)
                          (base_change_comul (r,s,w) (h,u) d) a b) c y =
                    hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                       (tensor_ring_inr (r,s,w) (h,u),v)
                       (base_change_comul (r,s,w) (h,u) d) a
                       (hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                          (tensor_ring_inr (r,s,w) (h,u),v)
                          (base_change_comul (r,s,w) (h,u) d) b c) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(w:D ring,z:E ring) v` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`w:D ring`; `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
      `z:E ring`; `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`;
      `v:D->E`; `a:((B#D->A)->bool)->E`]
     RING_HOMOMORPHISM_ALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`] BASE_CHANGE_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                               (tensor_ring_inr (r,s,w) (h,u),v) p /\
          algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                               (tensor_ring_inr (r,s,w) (h,u),v) q
          ==> algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
               (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u),v:D->E)
               (hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                  (tensor_ring_inr (r,s,w) (h,u),v)
                  (base_change_comul (r,s,w) (h,u) d) p q) /\
              !x. x IN ring_carrier s
                  ==> hopf_conv (w,tensor_ring (r,s,w) (h,u),z)
                        (tensor_ring_inr (r,s,w) (h,u),v)
                        (base_change_comul (r,s,w) (h,u) d) p q
                        (tensor_ring_inl (r,s,w) (h,u) x) =
                      hopf_conv (r,s,z) (h,v o u) d
                        (p o tensor_ring_inl (r,s,w) (h,u))
                        (q o tensor_ring_inl (r,s,w) (h,u)) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOPF_CONV_BASE_CHANGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HOPF_CONV_BASE_CHANGE_UNIQUE THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,z:E ring) ((v:D->E) o (u:A->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `w:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `hopf_conv (r,s,z) (h,(v:D->E) o (u:A->D)) d
     ((a:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w:D ring) (h,u))
     (hopf_conv (r,s,z) (h,v o u) d
       ((b:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u))
       ((c:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u))) x` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `hopf_conv (r,s,z) (h,(v:D->E) o (u:A->D)) d
     (hopf_conv (r,s,z) (h,v o u) d
       ((a:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w:D ring) (h,u))
       ((b:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u)))
     ((c:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u)) x` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC HOPF_CONV_ASSOC THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL];
    AP_THM_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The base change theorem (Waterhouse 1.6): s_w is a Hopf algebra over w,   *)
(* and for a w-algebra z the map p |-> p o inl is a bijection from the       *)
(* points of s_w in z to the points of s in z over r, with inverse q |->     *)
(* [q,v], and an isomorphism of point groups.                                *)
(* ------------------------------------------------------------------------- *)

let HOPF_ALGEBRA_BASE_CHANGE = prove
 (`!r s w (h:A->B) (u:A->D) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u
        ==> hopf_algebra (w,tensor_ring (r,s,w) (h,u))
                         (tensor_ring_inr (r,s,w) (h,u))
                         (base_change_comul (r,s,w) (h,u) d,
                          base_change_counit (r,s,w) (h,u) e,
                          base_change_antipode (r,s,w) (h,u) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `e:B->A`] BASE_CHANGE_COUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `i:B->B`] BASE_CHANGE_ANTIPODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
                 `d:B->(B#B->A)->bool`] BASE_CHANGE_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  SUBGOAL_THEN `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (e:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism
     (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,s,w) (h,u))
     (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,s,w) (h,u))
     (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o
      base_change_counit (r,s,w) (h,u) e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`w:D ring`; `\x:D. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> tensor_ring_inl (r,s,w) (h,u) ((h:A->B) ((e:B->A) x)) =
            tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)
                            ((u:A->D) (e x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_INL_INR THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [hopf_algebra] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:(B#D->A)->bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
    [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
        `d:B->(B#B->A)->bool`; `(h:A->B) o (e:B->A)`; `\x:B. x`; `\x:B. x`;
        `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o
         base_change_counit (r,s,w) (h,u) e`;
        `\x:(B#D->A)->bool. x`;
        `\x:(B#D->A)->bool. x`]
       HOPF_CONV_BASE_CHANGE_ENDO) THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM];
     MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
        `d:B->(B#B->A)->bool`; `\x:B. x`; `(h:A->B) o (e:B->A)`; `\x:B. x`;
        `\x:(B#D->A)->bool. x`;
        `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o
         base_change_counit (r,s,w) (h,u) e`;
        `\x:(B#D->A)->bool. x`]
       HOPF_CONV_BASE_CHANGE_ENDO) THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM];
     MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
        `d:B->(B#B->A)->bool`; `i:B->B`; `\x:B. x`; `(h:A->B) o (e:B->A)`;
        `base_change_antipode (r:A ring,s:B ring,w:D ring) (h,u) i`;
        `\x:(B#D->A)->bool. x`;
        `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o
         base_change_counit (r,s,w) (h,u) e`]
       HOPF_CONV_BASE_CHANGE_ENDO) THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM];
     MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`;
        `d:B->(B#B->A)->bool`; `\x:B. x`; `i:B->B`; `(h:A->B) o (e:B->A)`;
        `\x:(B#D->A)->bool. x`;
        `base_change_antipode (r:A ring,s:B ring,w:D ring) (h,u) i`;
        `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o
         base_change_counit (r,s,w) (h,u) e`]
       HOPF_CONV_BASE_CHANGE_ENDO) THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM]];
    MATCH_MP_TAC HOPF_CONV_BASE_CHANGE_ASSOC THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN
    ASM_SIMP_TAC[TENSOR_RING3_INJ]]);;

let HOPF_POINTS_BASE_CHANGE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        ring_homomorphism(w,z) v
        ==> (!p. p IN hopf_points (w,tensor_ring (r,s,w) (h,u),z)
                                  (tensor_ring_inr (r,s,w) (h,u),v)
                 ==> RESTRICTION (ring_carrier s)
                       (p o tensor_ring_inl (r,s,w) (h,u)) IN
                     hopf_points (r,s,z) (h,v o u) /\
                     RESTRICTION (ring_carrier(tensor_ring (r,s,w) (h,u)))
                       (tensor_ring_lift (r,s,w,z) (h,u,v o u)
                         (RESTRICTION (ring_carrier s)
                            (p o tensor_ring_inl (r,s,w) (h,u)),v)) = p) /\
            (!q. q IN hopf_points (r,s,z) (h,v o u)
                 ==> RESTRICTION (ring_carrier(tensor_ring (r,s,w) (h,u)))
                       (tensor_ring_lift (r,s,w,z) (h,u,v o u) (q,v)) IN
                     hopf_points (w,tensor_ring (r,s,w) (h,u),z)
                                 (tensor_ring_inr (r,s,w) (h,u),v) /\
                     RESTRICTION (ring_carrier s)
                       (RESTRICTION (ring_carrier(tensor_ring (r,s,w) (h,u)))
                          (tensor_ring_lift (r,s,w,z) (h,u,v o u) (q,v)) o
                        tensor_ring_inl (r,s,w) (h,u)) = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)) /\
    ring_homomorphism(s,tensor_ring (r,s,w) (h,u))
      (tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u)) /\
    algebra_homomorphism (r,w,z) (u,(v:D->E) o (u:A->D)) v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
                 RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
    ASM_REWRITE_TAC[algebra_homomorphism; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:((B#D->A)->bool)->E` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_RESTRICTION;
                 ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL] THEN
    SUBGOAL_THEN
     `tensor_ring_lift (r,s,w,z) (h,u,v o u)
        (RESTRICTION (ring_carrier s)
           ((p:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u)),v) =
      tensor_ring_lift (r:A ring,s:B ring,w:D ring,z:E ring)
        (h,u,(v:D->E) o (u:A->D)) (p o tensor_ring_inl (r,s,w) (h,u),v)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC
     `ring_carrier(tensor_ring (r:A ring,s:B ring,w:D ring) (h,u))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `y:(B#D->A)->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    UNDISCH_TAC
     `y IN ring_carrier(tensor_ring (r:A ring,s:B ring,w:D ring) (h,u))` THEN
    SPEC_TAC(`y:(B#D->A)->bool`,`y:(B#D->A)->bool`) THEN
    MATCH_MP_TAC TENSOR_RING_LIFT_UNIQUE THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `q:B->E` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `z:E ring`;
                   `h:A->B`; `u:A->D`; `v:D->E`; `q:B->E`]
     TENSOR_RING_LIFT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_inl (r:A ring,s:B ring,w:D ring) (h,u) x IN
      ring_carrier(tensor_ring (r,s,w) (h,u))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICTION; o_THM]]]);;

let HOPF_POINT_GROUP_BASE_CHANGE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        ring_homomorphism(w,z) v
        ==> group_isomorphism
             (hopf_point_group (w,tensor_ring (r,s,w) (h,u),z)
                (tensor_ring_inr (r,s,w) (h,u),v)
                (base_change_comul (r,s,w) (h,u) d,
                 base_change_counit (r,s,w) (h,u) e,
                 base_change_antipode (r,s,w) (h,u) i),
              hopf_point_group (r,s,z) (h,v o u) (d,e,i))
             (\p. RESTRICTION (ring_carrier s)
                    (p o tensor_ring_inl (r,s,w) (h,u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,z:E ring) ((v:D->E) o (u:A->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `w:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `z:E ring`;
                 `h:A->B`; `u:A->D`; `v:D->E`] HOPF_POINTS_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[HOPF_POINT_GROUP; HOPF_ALGEBRA_BASE_CHANGE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`p:((B#D->A)->bool)->E`; `q:((B#D->A)->bool)->E`] THEN
    REWRITE_TAC[IN_HOPF_POINTS] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,z) (h,(v:D->E) o (u:A->D)) d
        (RESTRICTION (ring_carrier s)
           ((p:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w:D ring) (h,u)))
        (RESTRICTION (ring_carrier s)
           ((q:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w) (h,u))) =
      hopf_conv (r,s,z) (h,v o u) d
        (p o tensor_ring_inl (r,s,w) (h,u))
        (q o tensor_ring_inl (r,s,w) (h,u))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; REWRITE_RULE[IN] HOPF_CONV_EXTENSIONAL] THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC HOPF_CONV_BASE_CHANGE THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `q:B->E` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC
     `RESTRICTION (ring_carrier(tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)))
        (tensor_ring_lift (r,s,w,z:E ring) (h,u,(v:D->E) o u) (q,v))` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`p:((B#D->A)->bool)->E`; `p':((B#D->A)->bool)->E`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `p:((B#D->A)->bool)->E` th) THEN
      MP_TAC(SPEC `p':((B#D->A)->bool)->E` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite flat group schemes: Hopf algebras that are finite (finitely        *)
(* generated) and flat as r-modules, a class stable under base change        *)
(* (HOPF_ALGEBRA_FINITE_FLAT_BASE_CHANGE). When s is free on a finite basis  *)
(* b its order is module_dimension r s = CARD b, and a base change to a      *)
(* nontrivial w has the same order (MODULE_DIMENSION_BASE_CHANGE). Over a    *)
(* field, the dimension of a tensor product of finitely generated modules,   *)
(* or of finite algebras, is the product of the dimensions                   *)
(* (MODULE_DIMENSION_TENSOR_MODULE, MODULE_DIMENSION_TENSOR_RING). Over a    *)
(* PID, finite and flat imply free, so the order is always defined           *)
(* (FINITE_FLAT_ALGEBRA_PID).                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_BASE_CHANGE = prove
 (`!r s w (h:A->B) (u:A->D) b.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        ~(ring_1 w = ring_0 w) /\
        module_basis r (algebra_module (r,s) h) b /\ FINITE b
        ==> module_dimension w
             (algebra_module (w,tensor_ring (r,s,w) (h,u))
                             (tensor_ring_inr (r,s,w) (h,u))) = CARD b /\
            module_dimension r (algebra_module (r,s) h) = CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 w:D = ring_0 w)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`] RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]] THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`; `free_module (w:D ring) (b:B->bool)`;
    `base_change_module (r,w:D ring) (u:A->D)
     (free_module (r:A ring) (b:B->bool))`;
    `algebra_module (w,tensor_ring (r,s,w) (h,u))
                    (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[ISOMORPHIC_BASE_CHANGE_FREE_MODULE; MODULE_FREE_MODULE;
                 MODULE_BASE_CHANGE_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`;
    `base_change_module (r,w:D ring) (u:A->D)
     (free_module (r:A ring) (b:B->bool))`;
    `base_change_module (r,w:D ring) (u:A->D)
     (algebra_module (r:A ring,s:B ring) h)`;
    `algebra_module (w,tensor_ring (r,s,w) (h,u))
                    (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_BASE_CHANGE_MODULE THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE;
                 ISOMORPHIC_MODULE_FREE_MODULE_BASIS];
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_BASE_CHANGE_TENSOR_RING_RIGHT;
                 MODULE_ALGEBRA_MODULE; MODULE_BASE_CHANGE_MODULE;
                 RING_HOMOMORPHISM_TENSOR_RING_INR]]);;

let MODULE_DIMENSION_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        field r /\ module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N
        ==> finitely_generated_module r (tensor_module r (M,N)) /\
            module_dimension r (tensor_module r (M,N)) =
            module_dimension r M * module_dimension r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `isomorphic_module (r:A ring)
     (tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)),
      tensor_module r (free_module r (b:B->bool),free_module r (c:C->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULE THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN CONJ_TAC THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; ISOMORPHIC_MODULE_FREE_MODULE_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (free_module r ((b:B->bool) CROSS (c:C->bool)),
      tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    REWRITE_TAC[MODULE_FREE_MODULE; MODULE_TENSOR_MODULE] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module (r:A ring) ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
      `tensor_module (r:A ring)
         (free_module r (b:B->bool),free_module r (c:C->bool))`;
      `free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool))`]
     ISOMORPHIC_MODULE_TRANS) THEN
    ASM_REWRITE_TAC[ISOMORPHIC_TENSOR_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool))`;
                 `tensor_module (r:A ring)
                  ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`]
                MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_TENSOR_MODULE;
               FINITELY_GENERATED_FREE_MODULE; FINITE_CROSS;
               MODULE_DIMENSION_FREE_MODULE; CARD_CROSS] THEN
  DISCH_THEN(K ALL_TAC) THEN BINOP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN ASM_REWRITE_TAC[]);;

let MODULE_DIMENSION_TENSOR_RING = prove
 (`!k s t (h:A->B) (u:A->C).
        field k /\ finite_algebra (k,s) h /\ finite_algebra (k,t) u
        ==> finite_algebra (k,tensor_ring (k,s,t) (h,u))
                           (tensor_ring_inl (k,s,t) (h,u) o h) /\
            module_dimension k
             (algebra_module (k,tensor_ring (k,s,t) (h,u))
                             (tensor_ring_inl (k,s,t) (h,u) o h)) =
            module_dimension k (algebra_module (k,s) h) *
            module_dimension k (algebra_module (k,t) u)`,
  REWRITE_TAC[finite_algebra] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k:A ring,tensor_ring (k,s,t) (h:A->B,u:A->C))
      (tensor_ring_inl (k,s,t) (h,u) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k:A ring,s:B ring) h`;
                 `algebra_module (k:A ring,t:C ring) u`]
    MODULE_DIMENSION_TENSOR_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `tensor_module k (algebra_module (k:A ring,s:B ring) h,
                      algebra_module (k:A ring,t:C ring) u)`;
    `algebra_module (k,tensor_ring (k,s,t) (h,u))
                    (tensor_ring_inl (k:A ring,s:B ring,t:C ring) (h,u) o h)`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_EQ_STRUCTURE THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `u:A->C`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let FINITE_FLAT_ALGEBRA_PID = prove
 (`!r s (h:A->B).
        PID r /\ finite_algebra (r,s) h /\ flat_algebra (r,s) h
        ==> ?b. FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
                module_dimension r (algebra_module (r,s) h) = CARD b`,
  REWRITE_TAC[finite_algebra; flat_algebra] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
    FLAT_MODULE_PID) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(algebra_module (r:A ring,s:B ring) h)`;
                 `SND(algebra_module (r:A ring,s:B ring) h)`]
    PID_TORSION_FREE_FREE) THEN
  ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]);;

let HOPF_ALGEBRA_FINITE_FLAT_BASE_CHANGE = prove
 (`!r s w (h:A->B) (u:A->D) d e i.
        hopf_algebra (r,s) h (d,e,i) /\
        finite_algebra (r,s) h /\ flat_algebra (r,s) h /\
        ring_homomorphism(r,w) u
        ==> hopf_algebra (w,tensor_ring (r,s,w) (h,u))
                         (tensor_ring_inr (r,s,w) (h,u))
                         (base_change_comul (r,s,w) (h,u) d,
                          base_change_counit (r,s,w) (h,u) e,
                          base_change_antipode (r,s,w) (h,u) i) /\
            finite_algebra (w,tensor_ring (r,s,w) (h,u))
                           (tensor_ring_inr (r,s,w) (h,u)) /\
            flat_algebra (w,tensor_ring (r,s,w) (h,u))
                         (tensor_ring_inr (r,s,w) (h,u))`,
  SIMP_TAC[HOPF_ALGEBRA_BASE_CHANGE; FINITE_ALGEBRA_BASE_CHANGE_RIGHT;
           FLAT_ALGEBRA_BASE_CHANGE_RIGHT]);;

(* ------------------------------------------------------------------------- *)
(* Translations by points (Waterhouse 11.4, toward the characteristic-0      *)
(* theorem). For a point g of s in r, the translation hopf_translation (r,s) *)
(* h d g = (h o g) * 1 is an algebra endomorphism of s with e o tau_g = g    *)
(* (HOPF_TRANSLATION). The convolution laws give tau_g o tau_g' = tau_(g' *  *)
(* g) and tau_e = 1, so tau_g is a ring automorphism with inverse the        *)
(* translation by g o i (HOPF_TRANSLATION_AUTOMORPHISM).                     *)
(* ------------------------------------------------------------------------- *)

let hopf_translation = new_definition
 `hopf_translation (r:A ring,s:B ring) (h:A->B) (d:B->(B#B->A)->bool) g =
        hopf_conv (r,s,s) (h,h) d (h o g) (\x. x)`;;

let HOPF_TRANSLATION = prove
 (`!r s (h:A->B) d e i g.
        hopf_algebra (r,s) h (d,e,i) /\ g IN hopf_points (r,s,r) (h,(\x. x))
        ==> algebra_homomorphism (r,s,s) (h,h)
                                 (hopf_translation (r,s) h d g) /\
            !x. x IN ring_carrier s
                ==> e(hopf_translation (r,s) h d g x) = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_HOPF_POINTS]) THEN
  REWRITE_TAC[hopf_translation] THEN
  SUBGOAL_THEN `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (g:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `r:A ring`; `h:A->B`; `h:A->B`;
    `\x:A. x`; `d:B->(B#B->A)->bool`; `(h:A->B) o (g:B->A)`; `\x:B. x`;
    `e:B->A`; `g:B->A`; `e:B->A`] HOPF_CONV_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(fun th -> SIMP_TAC[th])] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `g:B->A`]
    HOPF_CONV_IDENTITY) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; IN_HOPF_POINTS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,r) (h,(\x:A. x)) d (g:B->A)
      (RESTRICTION (ring_carrier s) ((\x. x) o (e:B->A))) =
    hopf_conv (r,s,r) (h,(\x. x)) d g e`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION; o_THM];
    SIMP_TAC[]]);;

let HOPF_TRANSLATION_COMPOSE = prove
 (`!r s (h:A->B) d e i g g'.
        hopf_algebra (r,s) h (d,e,i) /\
        g IN hopf_points (r,s,r) (h,(\x. x)) /\
        g' IN hopf_points (r,s,r) (h,(\x. x))
        ==> !x. x IN ring_carrier s
                ==> hopf_translation (r,s) h d g
                      (hopf_translation (r,s) h d g' x) =
                    hopf_translation (r,s) h d
                      (hopf_conv (r,s,r) (h,(\x. x)) d g' g) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`] HOPF_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (g:B->A)) /\
    algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (g':B->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV) [hopf_translation] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
    `h:A->B`; `d:B->(B#B->A)->bool`; `(h:A->B) o (g':B->A)`; `\x:B. x`;
    `hopf_translation (r:A ring,s:B ring) h d (g:B->A)`;
    `(h:A->B) o (g':B->A)`;
    `hopf_translation (r:A ring,s:B ring) h d (g:B->A)`]
   HOPF_CONV_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID; o_THM] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
  REWRITE_TAC[hopf_translation] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `(h:A->B) o (g':B->A)`;
    `(h:A->B) o (g:B->A)`; `\x:B. x`] HOPF_CONV_ASSOC) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN MATCH_MP_TAC HOPF_CONV_EQ THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r:A ring`; `s:B ring`; `h:A->B`; `\x:A. x`;
    `h:A->B`; `d:B->(B#B->A)->bool`; `g':B->A`; `g:B->A`; `h:A->B`;
    `(h:A->B) o (g':B->A)`; `(h:A->B) o (g:B->A)`] HOPF_CONV_COMPOSE_EQ) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP; o_THM]);;

let HOPF_TRANSLATION_IDENTITY = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i)
        ==> !x. x IN ring_carrier s
                ==> hopf_translation (r,s) h d
                      (RESTRICTION (ring_carrier s) ((\x. x) o e)) x = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  REWRITE_TAC[hopf_translation] THEN
  SUBGOAL_THEN
   `hopf_conv (r,s,s) (h,h) d
      ((h:A->B) o RESTRICTION (ring_carrier s) ((\x. x) o (e:B->A)))
      (\x. x) =
    hopf_conv (r,s,s) (h,h) d (h o e) (\x. x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION; o_THM];
    ASM_SIMP_TAC[]]);;

let HOPF_TRANSLATION_AUTOMORPHISM = prove
 (`!r s (h:A->B) d e i g.
        hopf_algebra (r,s) h (d,e,i) /\ g IN hopf_points (r,s,r) (h,(\x. x))
        ==> ring_automorphism s (hopf_translation (r,s) h d g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g' = RESTRICTION (ring_carrier s) ((g:B->A) o (i:B->B))` THEN
  SUBGOAL_THEN `(g':B->A) IN hopf_points (r,s,r) (h,(\x. x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
      HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`hopf_point_group (r,s,r) (h,(\x:A. x))
                                     (d,e,(i:B->B))`; `g:B->A`] GROUP_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `g:B->A`]
    HOPF_CONV_INVERSE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  EXISTS_TAC `hopf_translation (r:A ring,s:B ring) h d (g':B->A)` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`] HOPF_TRANSLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g':B->A`] HOPF_TRANSLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`; `g':B->A`]
    HOPF_TRANSLATION_COMPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g':B->A`; `g:B->A`]
    HOPF_TRANSLATION_COMPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_TRANSLATION_IDENTITY) THEN
  ASM_SIMP_TAC[algebra_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras over a field. Such an algebra is Artinian                 *)
(* (FINITE_ALGEBRA_FIELD_ARTINIAN), so the powers of each element x          *)
(* eventually satisfy x^n = x^(n+1) a (ARTINIAN_RING_POW_STABLE,             *)
(* artinian.ml). A nonzero vector of a finite-dimensional vector space has a *)
(* functional with value 1 there (MODULE_FUNCTIONAL_EXISTS, pidmodules.ml);  *)
(* so an element outside an ideal j of the algebra has a linear functional   *)
(* that vanishes on j and is 1 at the element                                *)
(* (FINITE_ALGEBRA_FUNCTIONAL_IDEAL). If the kernel of an algebra map e: s   *)
(* -> k consists of elements with x^p = 0, a power of the kernel is 0        *)
(* (FINITE_ALGEBRA_KERNEL_NILPOTENT). A nontrivial finite algebra has        *)
(* nonzero dimension (FINITE_ALGEBRA_DIMENSION_NONZERO); ideals J1 SUBSET J2 *)
(* with dim s/J1 <= dim s/J2 are equal                                       *)
(* (RING_IDEAL_EQ_BY_QUOTIENT_DIMENSION); and over a finite field, a map of  *)
(* one finite algebra onto another that is not one-to-one lowers the         *)
(* dimension (FINITE_ALGEBRA_DIMENSION_LT_IMAGE).                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_FIELD_ARTINIAN = prove
 (`!k s (h:A->B). field k /\ finite_algebra (k,s) h ==> artinian_ring s`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `artinian_module k (algebra_module (k:A ring,s:B ring) h)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k:A ring,s:B ring) h`;
                   `{ring_0 k:A}`] MODULE_MAXIMAL_IDEAL_FINITE_LENGTH) THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k:A ring,s:B ring) h`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MAXIMAL_IDEAL_0;
                 FIELD_IMP_NOETHERIAN_RING; IN_SING] THEN
    DISCH_THEN(K ALL_TAC) THEN ANTS_TAC THENL
     [REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP; IN_SING] THEN
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      SIMP_TAC[]];
    REWRITE_TAC[ARTINIAN_MODULE_EQ_DCC; ARTINIAN_RING_EQ_DCC;
                CONTRAPOS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `ring_ideal s ((c:num->B->bool) n)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBMODULE_RING_MODULE; ring_module; algebra_module;
                submodule] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_ALGEBRA_KERNEL_NILPOTENT = prove
 (`!k s (h:A->B) e p.
        field k /\ finite_algebra (k,s) h /\ ring_homomorphism(s,k) e /\
        ~(p = 0) /\
        (!x. x IN ring_carrier s /\ e x = ring_0 k ==> ring_pow s x
         p = ring_0 s)
        ==> ?m. ideal_pow s (ring_kernel (s,k) e) m = {ring_0 s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `s:B ring` ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_FIELD_ARTINIAN THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IDEAL_POW_MONO THEN
    REWRITE_TAC[SUBSET; ring_kernel; radical; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SING_SUBSET] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]]);;

let FINITE_ALGEBRA_DIMENSION_NONZERO = prove
 (`!k s (h:A->B).
        field k /\ finite_algebra (k,s) h /\ ~(ring_1 s = ring_0 s)
        ==> ~(module_dimension k (algebra_module (k,s) h) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B) /\
                finitely_generated_module k (algebra_module (k,s) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k:A ring,s:B ring) h)`;
                 `SND(algebra_module (k:A ring,s:B ring) h)`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k:A ring,s:B ring) h)`;
                 `SND(algebra_module (k:A ring,s:B ring) h)`; `b:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `module_basis k (algebra_module (k:A ring,s:B ring) h) {}` THEN
  REWRITE_TAC[algebra_module; module_basis; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group s:B group`;
                 `\a x. ring_mul s ((h:A->B) a) x`; `{}:B->bool`;
                 `{ring_0 s:B}`] MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTER_EMPTY; EMPTY_SUBSET] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_additive_group s:B group`;
                   `\a x. ring_mul s ((h:A->B) a) x`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`]
           MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(REWRITE_RULE[SUBSET; th2] th1))) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 s:B`) THEN
  REWRITE_TAC[RING_1; IN_SING] THEN ASM_REWRITE_TAC[]);;

let RING_IDEAL_EQ_BY_QUOTIENT_DIMENSION = prove
 (`!k s (h:A->B) J1 J2.
        field k /\ finite_algebra (k,s) h /\ ring_ideal s J1 /\
          ring_ideal s J2 /\
        J1 SUBSET J2 /\
        module_dimension k
          (algebra_module (k,quotient_ring s J1) (ring_coset s J1 o h)) <=
        module_dimension k
          (algebra_module (k,quotient_ring s J2) (ring_coset s J2 o h))
        ==> J1 = J2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (J2:B->bool)`; `J1:B->bool`;
                 `ring_coset s (J2:B->bool)`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; QUOTIENT_RING_0] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN J2` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL];
    STRIP_TAC] THEN
  ABBREV_TAC `f = ring_quotient_lift s J1 (ring_coset s (J2:B->bool))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,quotient_ring s J1) (ring_coset s J1 o (h:A->B)) /\
    ring_homomorphism(k,quotient_ring s J2) (ring_coset s J2 o (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `FST(algebra_module (k,quotient_ring s J1) (ring_coset s J1 o (h:A->B)))`;
     `SND(algebra_module (k,quotient_ring s J1) (ring_coset s J1 o (h:A->B)))`;
     `FST(algebra_module (k,quotient_ring s J2) (ring_coset s J2 o (h:A->B)))`;
     `SND(algebra_module (k,quotient_ring s J2) (ring_coset s J2 o (h:A->B)))`;
     `f:(B->bool)->(B->bool)`] MODULE_DIMENSION_SURJECTIVE_HOMOMORPHISM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `J1:B->bool`]
        FINITE_ALGEBRA_QUOTIENT_RING) THEN
      ASM_SIMP_TAC[finite_algebra];
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism];
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SUBSET; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `ring_coset s J1 (x:B)` THEN ASM_SIMP_TAC[] THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[]]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "group_id"))
        (concl th))) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset s J1 (x:B) = J1` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]]);;

let FINITE_ALGEBRA_DIMENSION_LT_IMAGE = prove
 (`!k (s:B ring) (s':C ring) (h:A->B) (h':A->C) f.
     field k /\ FINITE(ring_carrier k) /\ finite_algebra (k,s) h /\
       finite_algebra (k,s') h' /\
     IMAGE f (ring_carrier s) = ring_carrier s' /\
     ~(!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ f x = f y ==> x = y)
     ==> module_dimension k (algebra_module (k,s') h') < module_dimension k
         (algebra_module (k,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s) (h:A->B)`]
         CARD_MODULE_DIMENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s') (h':A->C)`]
         CARD_MODULE_DIMENSION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[finite_algebra]) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CARD(ring_carrier (s':C ring)) < CARD(ring_carrier (s:B ring))`
    MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> t = `IMAGE (f:B->C)`)) (lhs(concl th)))) THEN
    REWRITE_TAC[LT_LE] THEN ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_IMAGE_EQ_INJ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LT_EXP] THEN
  SUBGOAL_THEN `~(CARD(ring_carrier (k:A ring)) = 0)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY]; ARITH_TAC]);;

let FINITE_ALGEBRA_FUNCTIONAL_IDEAL = prove
 (`!k s (h:A->B) j x.
        field k /\ finite_algebra (k,s) h /\ ring_ideal s j /\
        x IN ring_carrier s /\ ~(x IN j)
        ==> ?l. module_homomorphism k
          (algebra_module (k,s) h,ring_module k) l /\
                (!y. y IN j ==> l y = ring_0 k) /\
                l x = ring_1 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,quotient_ring s j) (ring_coset s j o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `FST(algebra_module (k,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `SND(algebra_module (k,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `ring_coset s j (x:B)`] MODULE_FUNCTIONAL_EXISTS) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`]
      FINITE_ALGEBRA_QUOTIENT_RING) THEN
    ASM_SIMP_TAC[finite_algebra] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0;
                 RING_COSET_EQ_IDEAL] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `mu:(B->bool)->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(mu:(B->bool)->A) o ring_coset s j` THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `algebra_module (k,quotient_ring s j) (ring_coset s j o (h:A->B))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_RING_COSET; o_THM];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_coset s j (y:B) = ring_0(quotient_ring s j)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
          check (fun th -> concl th = `ring_ideal s (j:B->bool)`)) THEN
        UNDISCH_TAC `(y:B) IN j` THEN SET_TAC[];
        ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
      FIRST_X_ASSUM(MP_TAC o
                    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
        o check (fun th -> rand(concl th) = `mu:(B->bool)->A`)) THEN
      REWRITE_TAC[algebra_module; ring_module; group_homomorphism;
                  RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic-0 theorem, steps 1 and 2: the augmentation ideal I =   *)
(* ker e is idempotent (Waterhouse 11.4), and so is the kernel of every      *)
(* point. A functional l vanishing on I^2 gives the e-derivation a |-> l(a - *)
(* e(a)) into k (AUGMENTATION_DERIVATION). Convolving the generic point with *)
(* the point e + l t of s in the dual numbers k[t] gives an algebra map s -> *)
(* s[t] of the form a |-> a + D(a) t, so D is a derivation of s, and e o D = *)
(* l (HOPF_INVARIANT_DERIVATION). A derivation takes j^(m+1) into j^m        *)
(* (DERIVATION_IDEAL_POW); and if the x t lie in j with D(x t) congruent to  *)
(* 1 for t = t0 and to 0 otherwise, modulo j, then D of the monomial prod_t  *)
(* (x t)^(nu t) is nu(t0) times the monomial with the exponent of x t0       *)
(* lowered by one, modulo the power of j with exponent sum_t nu t            *)
(* (DERIVATION_MONOMIAL_LEADING). If x is in I but not in I^2, choose l with *)
(* l(x) = 1; x^n = x^(n+1) a for some n, and applying e o D^n to both sides  *)
(* gives n! = 0, impossible in characteristic 0                              *)
(* (HOPF_AUGMENTATION_IDEMPOTENT). The translation by a point g is an        *)
(* automorphism carrying ker g onto I (HOPF_POINT_KERNEL_IDEMPOTENT).        *)
(* ------------------------------------------------------------------------- *)

let AUGMENTATION_DERIVATION = prove
 (`!k s (h:A->B) e l.
        ring_homomorphism(k,s) h /\
        algebra_homomorphism (k,s,k) (h,(\x. x)) e /\
        module_homomorphism k (algebra_module (k,s) h,ring_module k) l /\
        (!y. y IN ideal_pow s (ring_kernel (s,k) e) 2 ==> l y = ring_0 k)
        ==> derivation (k,s) h
             (FST(ring_module k),\a. SND(ring_module k) (e a))
             (\a. l(ring_sub s a (h(e a))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism; BETA_THM] o
    check (fun th -> rand(concl th) = `e:B->A`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(k:A ring,s:B ring) h`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) e`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; algebra_module; ring_module; FST;
                 SND; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `l:B->A`)) THEN
  SUBGOAL_THEN `ring_ideal s (ring_kernel (s,k) (e:B->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier s
        ==> ring_sub s a ((h:A->B)((e:B->A) a)) IN ring_carrier s /\
            ring_sub s a (h(e a)) IN ring_kernel (s,k) e /\
            h(e a) IN ring_carrier s`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B)((e:B->A) a) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; ring_kernel; IN_ELIM_THM] THEN
    REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG];
    ALL_TAC] THEN
  REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub s (ring_add s x y)
        (ring_add s ((h:A->B)((e:B->A) x)) (h(e y))) =
      ring_add s (ring_sub s x (h(e x))) (ring_sub s y (h(e y)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(h:A->B)((e:B->A) x) IN ring_carrier s /\
                    (h:A->B)((e:B->A) y) IN ring_carrier s` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
      UNDISCH_TAC `(y:B) IN ring_carrier s` THEN
      SPEC_TAC(`(h:A->B)((e:B->A) x)`,`X1:B`) THEN
      SPEC_TAC(`(h:A->B)((e:B->A) y)`,`Y1:B`) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub s (ring_mul s x y)
        (ring_mul s ((h:A->B)((e:B->A) x)) (h(e y))) =
      ring_add s
       (ring_add s (ring_mul s (h(e x)) (ring_sub s y (h(e y))))
                   (ring_mul s (h(e y)) (ring_sub s x (h(e x)))))
       (ring_mul s (ring_sub s x (h(e x))) (ring_sub s y (h(e y))))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(h:A->B)((e:B->A) x) IN ring_carrier s /\
                    (h:A->B)((e:B->A) y) IN ring_carrier s` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
      UNDISCH_TAC `(y:B) IN ring_carrier s` THEN
      SPEC_TAC(`(h:A->B)((e:B->A) x)`,`X1:B`) THEN
      SPEC_TAC(`(h:A->B)((e:B->A) y)`,`Y1:B`) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul s (ring_sub s x ((h:A->B)((e:B->A) x))) (ring_sub s y (h(e y)))
      IN ideal_pow s (ring_kernel (s,k) e) 2`
    ASSUME_TAC THENL
     [REWRITE_TAC[num_CONV `2`; ideal_pow] THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
      MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub s x ((h:A->B)((e:B->A) x)) IN ring_carrier s /\
      ring_sub s y ((h:A->B)((e:B->A) y)) IN ring_carrier s /\
      (h:A->B)((e:B->A) x) IN ring_carrier s /\
      (h:A->B)((e:B->A) y) IN ring_carrier s /\
      (e:B->A) x IN ring_carrier k /\ (e:B->A) y IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul s ((h:A->B)((e:B->A) x)) (ring_sub s y (h(e y))) IN
      ring_carrier s /\
      ring_mul s ((h:A->B)((e:B->A) y)) (ring_sub s x (h(e x))) IN
      ring_carrier s /\
      ring_mul s (ring_sub s x ((h:A->B)((e:B->A) x))) (ring_sub s y (h(e y)))
      IN ring_carrier s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD] THEN MATCH_MP_TAC RING_ADD_RZERO THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL]]);;

let HOPF_INVARIANT_DERIVATION = prove
 (`!k s (h:A->B) d e i dl.
        hopf_algebra (k,s) h (d,e,i) /\
        derivation (k,s) h (FST(ring_module k),\a. SND(ring_module k) (e a)) dl
        ==> ?D. derivation (k,s) h (ring_module s) D /\
                !x. x IN ring_carrier s ==> e(D x) = dl x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] o
    check (fun th -> rand(concl th) = `dl:B->A`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism; BETA_THM] o
    check (fun th -> rand(concl th) = `e:B->A`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(k:A ring,s:B ring) h`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) e`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,trivial_extension_ring (s:B ring) (ring_module s))
    (\x:B. x,ring_0 (s:B ring)) /\
    ring_homomorphism(s,trivial_extension_ring (s:B ring) (ring_module s))
      (\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x)) /\
    ring_homomorphism(s,trivial_extension_ring (k:A ring) (ring_module k))
      (\x:B. (e:B->A) x,(dl:B->A) x) /\
    ring_homomorphism(k,trivial_extension_ring (k:A ring) (ring_module k))
      (\c:A. c,ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `ring_module s:B group#(B->B->B)`]
        RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION) THEN
      REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP];
      MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
        `\x:B. (h:A->B)(e x)`; `ring_module s:B group#(B->B->B)`;
        `\x:B. (h:A->B)(dl x)`]
       RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION)) THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[MODULE_RING_MODULE] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
        ASM_SIMP_TAC[RING_MUL; RING_ADD]];
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE];
      MP_TAC(ISPECL [`k:A ring`; `ring_module k:A group#(A->A->A)`]
        RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION) THEN
      REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (k,s,trivial_extension_ring (s:B ring) (ring_module s))
    (h,(\x:B. x,ring_0 (s:B ring)) o (h:A->B)) (\x:B. x,ring_0 (s:B ring)) /\
    algebra_homomorphism (k,s,trivial_extension_ring (s:B ring) (ring_module s))
      (h,(\x:B. x,ring_0 (s:B ring)) o (h:A->B))
      (\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM; PAIR_EQ] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:B ring`; `trivial_extension_ring (s:B ring) (ring_module s)`;
    `h:A->B`; `(\x:B. x,ring_0 (s:B ring)) o (h:A->B)`;
    `d:B->(B#B->A)->bool`; `\x:B. x,ring_0 (s:B ring)`;
    `\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x)`] HOPF_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:B ring`; `trivial_extension_ring (s:B ring) (ring_module s)`;
    `s:B ring`; `h:A->B`; `(\x:B. x,ring_0 (s:B ring)) o (h:A->B)`;
    `h:A->B`; `d:B->(B#B->A)->bool`; `\x:B. x,ring_0 (s:B ring)`;
    `\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x)`; `FST:B#B->B`;
    `\x:B. x`; `(h:A->B) o (e:B->A)`] HOPF_CONV_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; o_THM] THEN
    SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST; MODULE_RING_MODULE];
    ASM_SIMP_TAC[] THEN DISCH_TAC] THEN
  EXISTS_TAC `SND o hopf_conv
              (k:A ring,s:B ring,trivial_extension_ring (s:B ring)
               (ring_module s)) (h:A->B,(\x:B. x,ring_0 (s:B ring)) o h)
              (d:B->(B#B->A)->bool) (\x:B. x,ring_0 (s:B ring))
              (\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [algebra_homomorphism] o check
        (fun th -> rand(concl th) =
         `hopf_conv (k:A ring,s:B ring,trivial_extension_ring (s:B ring)
                     (ring_module s)) (h:A->B,(\x:B. x,ring_0 (s:B ring)) o h)
          (d:B->(B#B->A)->bool) (\x:B. x,ring_0 (s:B ring))
          (\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x))`)) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(trivial_extension_ring (s:B ring) (ring_module s),
                      trivial_extension_ring (k:A ring) (ring_module k))
    (\p:B#B. (e:B->A)(FST p),e(SND p))`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `trivial_extension_ring (s:B ring) (ring_module s)`;
      `k:A ring`; `(\x:B. x,ring_0 (s:B ring)) o (h:A->B)`;
      `\p:B#B. (e:B->A)(FST p)`;
      `ring_module k:A group#(A->A->A)`; `\p:B#B. (e:B->A)(SND p)`]
     RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[MODULE_RING_MODULE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST; MODULE_RING_MODULE];
      REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                  TRIVIAL_EXTENSION_RING_MODULE; FORALL_PAIR_THM; IN_CROSS;
                  o_THM] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:B ring`; `trivial_extension_ring (s:B ring) (ring_module s)`;
    `trivial_extension_ring (k:A ring) (ring_module k)`; `h:A->B`;
    `(\x:B. x,ring_0 (s:B ring)) o (h:A->B)`;
    `\c:A. c,ring_0 (k:A ring)`; `d:B->(B#B->A)->bool`;
    `\x:B. x,ring_0 (s:B ring)`; `\x:B. (h:A->B)((e:B->A) x),h((dl:B->A) x)`;
    `\p:B#B. (e:B->A)(FST p),e(SND p)`;
    `(\c:A. c,ring_0 (k:A ring)) o (e:B->A)`; `\x:B. (e:B->A) x,(dl:B->A) x`]
      HOPF_CONV_COMPOSE_EQ) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM; PAIR_EQ] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `hopf_conv (k,s,trivial_extension_ring (k:A ring) (ring_module k))
    (h,\c:A. c,ring_0 (k:A ring)) d ((\c:A. c,ring_0 (k:A ring)) o (e:B->A))
    (\x:B. (e:B->A) x,(dl:B->A) x) =
    hopf_conv (k,s,trivial_extension_ring (k:A ring) (ring_module k))
      (h,\c:A. c,ring_0 (k:A ring)) d
     (RESTRICTION (ring_carrier s) ((\c:A. c,ring_0 (k:A ring)) o e))
     (RESTRICTION (ring_carrier s) (\x:B. (e:B->A) x,(dl:B->A) x))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC HOPF_CONV_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `RESTRICTION:(B->bool)->(B->A#A)->B->A#A`))
        (concl th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:B ring`; `trivial_extension_ring (k:A ring) (ring_module k)`;
    `h:A->B`; `\c:A. c,ring_0 (k:A ring)`;
    `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
    `RESTRICTION (ring_carrier s) (\x:B. (e:B->A) x,(dl:B->A) x)`]
   HOPF_CONV_IDENTITY) THEN
  ASM_REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_SIMP_TAC[algebra_homomorphism; PAIR_EQ];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  ASM_REWRITE_TAC[RESTRICTION; PAIR_EQ] THEN SIMP_TAC[]);;

let DERIVATION_IDEAL_POW = prove
 (`!k s (h:A->B) D j m.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        ring_ideal s j
        ==> !z. z IN ideal_pow s j (m + 1) ==> D z IN ideal_pow s j m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  SUBGOAL_THEN `(j:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; IDEAL_POW_0; IDEAL_POW_1] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow s j (SUC m + 1) SUBSET
    {z | z IN ideal_pow s j (SUC m + 1) /\ (D:B->B) z IN ideal_pow s j (SUC m)}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [ARITH_RULE `SUC m + 1 = SUC(m + 1)`] THEN
  GEN_REWRITE_TAC LAND_CONV [IDEAL_POW_SUC] THEN
  MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] RING_IDEAL_IDEAL_POW) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!n z. z IN ideal_pow s j n ==> (z:B) IN ring_carrier s`
    ASSUME_TAC THENL
    [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_RING_IDEAL_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:B` o MATCH_MP DERIVATION_NEG o
        check (fun th -> rand(concl th) = `D:B->B`)) THEN
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_MESON_TAC[IN_RING_IDEAL_NEG];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier s /\ (y:B) IN ring_carrier s`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[IN_RING_IDEAL_ADD];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[IN_RING_IDEAL_LMUL]; ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[IN_RING_IDEAL_LMUL]; ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ideal_pow s j (SUC m + 1) SUBSET ideal_pow s
                    (j:B->bool) (SUC m)`
      MP_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ASM SET_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] RING_IDEAL_IDEAL_POW) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!n z. z IN ideal_pow s j n ==> (z:B) IN ring_carrier s`
    ASSUME_TAC THENL
    [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier s /\ (b:B) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC(m + 1)`; IDEAL_POW_SUC] THEN
    ASM_SIMP_TAC[RING_MUL_IN_IDEAL_PROD] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
      ASM_SIMP_TAC[GSYM IDEAL_POW_SUC] THEN ASM_MESON_TAC[ADD1]]]);;

let DERIVATION_MONOMIAL_LEADING = prove
 (`!k s (h:A->B) D j (x:K->B) nu tt t0.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        ring_ideal s j /\ FINITE tt /\ t0 IN tt /\
        (!t. t IN tt ==> x t IN j) /\
        (!t. t IN tt
             ==> ring_sub s (D(x t))
               (if t = t0 then ring_1 s else ring_0 s) IN j)
        ==> ring_sub s (D(ring_product s tt (\t. ring_pow s (x t) (nu t))))
             (ring_mul s (ring_of_num s (nu t0))
               (ring_product s tt
                 (\t. ring_pow s (x t) (if t = t0 then nu t - 1 else nu t))))
            IN ideal_pow s j (nsum tt nu)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN tt ==> (x:K->B) t IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:K->B`;
                 `nu:K->num`; `tt:K->bool`] DERIVATION_RING_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul s (ring_of_num s (nu t0))
     (ring_product s tt
       (\t. ring_pow s ((x:K->B) t) (if t = t0 then nu t - 1 else nu t))) =
    ring_sum s tt
     (\t. ring_mul s (ring_of_num s (nu t))
           (ring_mul s
             (ring_product s tt
               (\t'. ring_pow s (x t') (if t' = t then nu t' - 1 else nu t')))
             (if t = t0 then ring_1 s else ring_0 s)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!t. ring_mul s (ring_of_num s (nu t))
           (ring_mul s
             (ring_product s tt
               (\t'. ring_pow s ((x:K->B) t')
                (if t' = t then nu t' - 1 else nu t')))
             (if t = t0 then ring_1 s else ring_0 s)) =
          if t = t0
          then ring_mul s (ring_of_num s (nu t0))
                (ring_product s tt
                  (\t. ring_pow s (x t) (if t = t0 then nu t - 1 else nu t)))
          else ring_0 s`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `t:K` THEN ASM_CASES_TAC `t:K = t0` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_PRODUCT; RING_OF_NUM];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_PRODUCT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:K. (if t = t0 then ring_1 s else ring_0 s:B) IN
                ring_carrier s`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN tt ==> (D:B->B)((x:K->B) t) IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_PRODUCT]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  X_GEN_TAC `t:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(nu:K->num) t = 0` THENL
   [ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO; RING_MUL; RING_PRODUCT;
                 RING_SUB_REFL; RING_0] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_MUL; RING_OF_NUM; RING_PRODUCT] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_NUM] THEN
  SUBGOAL_THEN
   `nsum tt nu = nsum tt
    (\t'. if t' = t then (nu:K->num) t' - 1 else nu t') + 1`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`nu:K->num`; `tt:K->bool`; `t:K`] NSUM_DELETE) THEN
    MP_TAC(ISPECL [`\t'. if t' = t then (nu:K->num) t' - 1 else nu t'`;
                   `tt:K->bool`; `t:K`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `nsum (tt DELETE t) (\t'. if t' = t then (nu:K->num) t' - 1 else nu t') =
      nsum (tt DELETE t) nu`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[IN_DELETE]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
  MATCH_MP_TAC RING_PRODUCT_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[]);;

let HOPF_AUGMENTATION_IDEMPOTENT = prove
 (`!k s (h:A->B) d e i.
        field k /\ ring_char k = 0 /\ finite_algebra (k,s) h /\
        hopf_algebra (k,s) h (d,e,i)
        ==> ideal_pow s (ring_kernel (s,k) e) 2 = ring_kernel (s,k) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism; BETA_THM] o
    check (fun th -> rand(concl th) = `e:B->A`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) e`)) THEN
  SUBGOAL_THEN `ring_ideal s (ring_kernel (s,k) (e:B->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `ring_kernel (s,k) (e:B->A)`; `1`; `2`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier s /\ (e:B->A) x = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN ring_kernel (s,k) (e:B->A)` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`;
                 `ideal_pow s (ring_kernel (s,k) (e:B->A)) 2`; `x:B`]
    FINITE_ALGEBRA_FUNCTIONAL_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `e:B->A`; `l:B->A`]
    AUGMENTATION_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`;
                 `\a:B. (l:B->A)(ring_sub s a (h((e:B->A) a)))`]
    HOPF_INVARIANT_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
      check (fun th -> rand(concl th) = `D:B->B`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->A)((D:B->B) x) = ring_1 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th =
             `ring_homomorphism(k:A ring,s:B ring) h`)) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `x:B`] ARTINIAN_RING_POW_STABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_ALGEBRA_FIELD_ARTINIAN THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_ITER_POW_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `1`; `a:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_ITER_POW_LEADING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `ring_1 s:B`]) THEN
  REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul s (ring_pow s x N) (ring_1 s) =
    ring_mul s (ring_pow s (x:B) (1 + N)) a`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN
    REWRITE_TAC[ARITH_RULE `1 + N = N + 1`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_POW; RING_POW_1] THEN
  SUBGOAL_THEN
   `ring_pow s ((D:B->B) x) N IN ring_carrier s /\
    ring_mul s (ring_of_num s (FACT N)) (ring_pow s ((D:B->B) x) N) IN
    ring_carrier s /\
    ring_mul s x (c:B) IN ring_carrier s /\
    ring_mul s x (c':B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `e:B->A`) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_POW] THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) o
    check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) e`)) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) o
    check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) e`)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW_ONE; RING_MUL_RID; RING_ADD_RZERO;
               RING_OF_NUM] THEN
  FIRST_ASSUM(MP_TAC o SPEC `FACT N` o GEN_REWRITE_RULE I [RING_CHAR_EQ_0] o
    check (fun th -> concl th = `ring_char (k:A ring) = 0`)) THEN
  REWRITE_TAC[FACT_NZ] THEN MESON_TAC[]);;

let HOPF_POINT_KERNEL_IDEMPOTENT = prove
 (`!k s (h:A->B) d e i g.
        field k /\ ring_char k = 0 /\ finite_algebra (k,s) h /\
        hopf_algebra (k,s) h (d,e,i) /\ g IN hopf_points (k,s,k) (h,(\x. x))
        ==> ideal_pow s (ring_kernel (s,k) g) 2 = ring_kernel (s,k) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_AUGMENTATION_IDEMPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`] HOPF_TRANSLATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `g:B->A`]
    HOPF_TRANSLATION_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  ABBREV_TAC `t = hopf_translation (k:A ring,s:B ring) h d (g:B->A)` THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->B` STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_HOPF_POINTS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism] o
    check (fun th -> rand(concl th) = `g:B->A`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[algebra_homomorphism] o
    check (fun th -> rand(concl th) = `e:B->A`)) THEN
  SUBGOAL_THEN
   `ring_ideal s (ring_kernel (s,k) (e:B->A)) /\
    ring_ideal s (ring_kernel (s,k) (g:B->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (u:B->B) (ring_kernel (s,k) (e:B->A)) = ring_kernel (s,k) g`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(u:B->B) z IN ring_carrier s` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `s:B ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(u:B->B) z` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `e:B->A`)) (concl th) &&
                         can (find_term ((=) `t:B->B`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `(t:B->B) y` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `ring_kernel (s,k) (g:B->A)`; `1`; `2`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; ARITH];
    GEN_REWRITE_TAC LAND_CONV [SYM(ASSUME
     `IMAGE (u:B->B) (ring_kernel (s,k) (e:B->A)) = ring_kernel (s,k) g`)] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(ASSUME
     `ideal_pow s (ring_kernel (s,k) (e:B->A)) 2 = ring_kernel (s,k) e`)] THEN
    MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic-0 theorem, step 3: an algebraically closed field k.    *)
(* The residue field of a maximal ideal m of a finite k-algebra s is a       *)
(* finite, hence algebraic, extension of k, so it is k and m is the kernel   *)
(* of a point (ALGEBRAICALLY_CLOSED_MAXIMAL_IDEAL_POINT). Kernels of points  *)
(* are maximal (HOPF_POINT_KERNEL_MAXIMAL) and determine the point           *)
(* (HOPF_POINTS_EQ_KERNEL). In an Artinian ring whose maximal ideals are     *)
(* idempotent the Jacobson radical, the product of the maximal ideals,       *)
(* equals its own powers and is nilpotent, so it and the nilradical are 0    *)
(* (ARTINIAN_RING_IDEMPOTENT_MAXIMAL, artinian.ml). Then evaluation at the   *)
(* points is a k-linear bijection from s onto free_module k (points), onto   *)
(* by the Chinese remainder theorem (ALGEBRAICALLY_CLOSED_REDUCED_POINTS).   *)
(* For a Hopf algebra in characteristic 0 every maximal ideal is idempotent  *)
(* by step 2, so s is reduced and has as many points as its rank             *)
(* (HOPF_ALGEBRA_ALGEBRAICALLY_CLOSED_CHAR_0).                               *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_EQ_KERNEL = prove
 (`!k s (h:A->B) g g'.
        ring_homomorphism(k,s) h /\
        g IN hopf_points (k,s,k) (h,(\x. x)) /\
        g' IN hopf_points (k,s,k) (h,(\x. x)) /\
        ring_kernel (s,k) g = ring_kernel (s,k) g'
        ==> g = g'`,
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism; BETA_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:B->A) x IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)((g:B->A) x) IN ring_carrier s` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub s x ((h:A->B)((g:B->A) x)) IN ring_kernel (s,k) g`
  MP_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
      check (fun th -> concl th =
             `ring_homomorphism(s:B ring,k:A ring) g`)) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
      check (fun th -> concl th =
             `ring_homomorphism(s:B ring,k:A ring) g'`)) THEN
    SUBGOAL_THEN `(g':B->A) x IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[]]]);;

let HOPF_POINT_KERNEL_MAXIMAL = prove
 (`!k s (h:A->B) g.
        field k /\ ring_homomorphism(k,s) h /\
        g IN hopf_points (k,s,k) (h,(\x. x))
        ==> maximal_ideal s (ring_kernel (s,k) g)`,
  REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism; BETA_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `k:A ring`; `g:B->A`]
    FIRST_RING_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_image (s,k) (g:B->A) = ring_carrier k` SUBST1_TAC THENL
   [REWRITE_TAC[ring_image; EXTENSION; IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXISTS_TAC `(h:A->B) c` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_FIELDNESS) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_IDEAL_RING_KERNEL]]);;

let ALGEBRAICALLY_CLOSED_MAXIMAL_IDEAL_POINT = prove
 (`!k s (h:A->B) m.
        algebraically_closed_field k /\ finite_algebra (k,s) h /\
        maximal_ideal s m
        ==> ?g. g IN hopf_points (k,s,k) (h,(\x. x)) /\
                ring_kernel (s,k) g = m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring s (m:B->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,quotient_ring s m) (ring_coset s m o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `quotient_ring s (m:B->bool)`;
                 `ring_coset s m o (h:A->B)`]
    ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[finite_extension; field_extension] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL];
      MP_TAC(ISPECL [`k:A ring`; `quotient_ring s (m:B->bool)`;
                     `ring_coset s m o (h:A->B)`]
        FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `m:B->bool`]
        FINITE_ALGEBRA_QUOTIENT_RING) THEN
      ASM_SIMP_TAC[finite_algebra]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(s,k) ((q:(B->bool)->A) o ring_coset s m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring s (m:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION (ring_carrier s)
              ((q:(B->bool)->A) o ring_coset s m)` THEN
  REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN
    ASM_REWRITE_TAC[algebra_homomorphism] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `q:(B->bool)->A`)) (concl th) &&
                       fst(dest_var(fst(dest_forall(concl th)))) = "x")) THEN
    ASM_REWRITE_TAC[o_THM; BETA_THM];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier s` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
      check (fun th -> concl th = `ring_ideal s (m:B->bool)`)) THEN
    UNDISCH_TAC `~((y:B) IN ring_carrier s)` THEN SET_TAC[]] THEN
  SUBGOAL_THEN `ring_coset s m (y:B) IN ring_carrier(quotient_ring s m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_coset s m (y:B) = ring_0(quotient_ring s m)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_coset s m (y:B)` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `q:(B->bool)->A`)) (concl th) &&
                       fst(dest_var(fst(dest_forall(concl th)))) = "y")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th =
        `ring_homomorphism(k,quotient_ring s m) (ring_coset s m o (h:A->B))`));
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th =
        `ring_homomorphism(quotient_ring s m,k) (q:(B->bool)->A)`))]);;

let ALGEBRAICALLY_CLOSED_REDUCED_POINTS = prove
 (`!k s (h:A->B).
        algebraically_closed_field k /\ finite_algebra (k,s) h /\
        jacobson_radical s = {ring_0 s}
        ==> FINITE(hopf_points (k,s,k) (h,(\x. x))) /\
            CARD(hopf_points (k,s,k) (h,(\x. x))) =
            module_dimension k (algebra_module (k,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  SUBGOAL_THEN
   `!g. g IN hopf_points (k,s,k) (h,(\x. x))
        ==> ring_homomorphism(s,k) (g:B->A) /\
            (!a. a IN ring_carrier k ==> g((h:A->B) a) = a) /\
            maximal_ideal s (ring_kernel (s,k) g) /\
            g IN EXTENSIONAL (ring_carrier s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `g:B->A`]
      HOPF_POINT_KERNEL_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B->A) IN hopf_points (k,s,k) (h,(\x. x))` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism; BETA_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(hopf_points (k,s,k) (h,(\x:A. x)):(B->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_kernel (s:B ring,k:A ring)`;
                   `{m:B->bool | maximal_ideal s m}`;
                   `hopf_points (k,s,k) (h,(\x:A. x)):(B->A)->bool`]
      FINITE_IMAGE_INJ_GENERAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`g:B->A`; `g':B->A`] THEN STRIP_TAC THEN
        MATCH_MP_TAC HOPF_POINTS_EQ_KERNEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `s:B ring`; `h:A->B`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC ARTINIAN_RING_FINITE_MAXIMAL THEN
        MATCH_MP_TAC FINITE_ALGEBRA_FIELD_ARTINIAN THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_FREE_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `\x:B. RESTRICTION (hopf_points (k,s,k) (h,(\x:A. x)))
                                (\g:B->A. g x)` THEN
  ABBREV_TAC `P = hopf_points (k,s,k) (h,(\x:A. x)):(B->A)->bool` THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s
          ==> RESTRICTION P (\g:B->A. g x) IN
              cartesian_product P (\i. ring_carrier k) /\
              FINITE {g | g IN P /\ ~(RESTRICTION P (\g:B->A. g x) g =
                                      ring_0 k)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `g:B->A` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:(B->A)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier s /\ y IN ring_carrier s
            ==> RESTRICTION P (\g:B->A. g(ring_add s x y)) =
                RESTRICTION P (\i. ring_add k (RESTRICTION P (\g. g x) i)
                                              (RESTRICTION P (\g. g y) i))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:B->A` THEN
    DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->A` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                           (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) o
      check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) g`));
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; FREE_MODULE; FST; SND; RING_ADDITIVE_GROUP;
              SUM_GROUP_CLAUSES] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:B->A` THEN
    DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                           (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
        check (fun th -> concl th = `ring_homomorphism(s:B ring,k:A ring) g`))];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:(B->A)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `P:(B->A)->bool`;
                   `\g:B->A. ring_kernel (s,k) g`;
                   `\g:B->A. (h:A->B)((c:(B->A)->A) g)`]
      CHINESE_REMAINDER_IDEALS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `g:B->A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o
          check (fun th -> is_forall(concl th) &&
                           can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                               (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
          `k:A ring` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(c:(B->A)->A) IN cartesian_product P
                     (\i. ring_carrier k)` THEN
        REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[pairwise] THEN
        MAP_EVERY X_GEN_TAC [`g:B->A`; `g':B->A`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o
          check (fun th -> is_forall(concl th) &&
                           can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                               (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `g':B->A` o
          check (fun th -> is_forall(concl th) &&
                           can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                               (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[MAXIMAL_IDEAL_COMAXIMAL; RING_IDEAL_RING_KERNEL] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `ring_kernel (s,k) (g':B->A) = ring_kernel (s,k) g`
        ASSUME_TAC THENL
         [UNDISCH_TAC `maximal_ideal s (ring_kernel (s,k) (g':B->A))` THEN
          REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `ring_kernel (s,k) (g:B->A)` o
                     CONJUNCT2) THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET];
          ALL_TAC] THEN
        UNDISCH_TAC `~(g:B->A = g')` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC HOPF_POINTS_EQ_KERNEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `s:B ring`; `h:A->B`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `P:(B->A)->bool` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:(B->A)->A) IN cartesian_product P
                     (\i. ring_carrier k)` THEN
        SIMP_TAC[cartesian_product; IN_ELIM_THM; IN];
        ALL_TAC] THEN
      X_GEN_TAC `g:B->A` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:B->A` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `ring_sub:B ring->B->B->B`))
                           (concl th))) THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                             (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c:(B->A)->A) g IN ring_carrier k` ASSUME_TAC THENL
       [UNDISCH_TAC `(c:(B->A)->A) IN cartesian_product P
                     (\i. ring_carrier k)` THEN
        REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)((c:(B->A)->A) g) IN ring_carrier s`
        ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(g:B->A) x IN ring_carrier k` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `s:B ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `(g:B->A) (ring_sub s x ((h:A->B)((c:(B->A)->A) g))) = ring_0 k` THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
        check (fun th -> concl th =
               `ring_homomorphism(s:B ring,k:A ring) g`)) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub s x y IN jacobson_radical (s:B ring)` MP_TAC THENL
     [REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      X_GEN_TAC `m:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `m:B->bool`]
        ALGEBRAICALLY_CLOSED_MAXIMAL_IDEAL_POINT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B->A`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      SUBGOAL_THEN `(g:B->A) IN P` ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=)
                     `maximal_ideal:B ring->(B->bool)->bool`))
                             (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
        check (fun th -> concl th =
               `ring_homomorphism(s:B ring,k:A ring) g`)) THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `g:B->A` o
        check (fun th -> is_eq(concl th) &&
                         can (find_term ((=)
                     `RESTRICTION:((B->A)->bool)->((B->A)->A)->(B->A)->A`))
                             (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[RING_SUB_EQ_0]]]);;

let HOPF_ALGEBRA_ALGEBRAICALLY_CLOSED_CHAR_0 = prove
 (`!k s (h:A->B) d e i.
        algebraically_closed_field k /\ ring_char k = 0 /\
        finite_algebra (k,s) h /\ hopf_algebra (k,s) h (d,e,i)
        ==> radical s {ring_0 s} = {ring_0 s} /\
            FINITE(hopf_points (k,s,k) (h,(\x. x))) /\
            CARD(hopf_points (k,s,k) (h,(\x. x))) =
            module_dimension k (algebra_module (k,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `s:B ring` ARTINIAN_RING_IDEMPOTENT_MAXIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ALGEBRA_FIELD_ARTINIAN THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `m:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `m:B->bool`]
        ALGEBRAICALLY_CLOSED_MAXIMAL_IDEAL_POINT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B->A`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      MATCH_MP_TAC HOPF_POINT_KERNEL_IDEMPOTENT THEN
      MAP_EVERY EXISTS_TAC
       [`h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_REDUCED_POINTS THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic-0 theorem, step 4: any field k of characteristic 0,    *)
(* with a homomorphism u into an algebraically closed field K. The           *)
(* characteristic passes to K (RING_CHAR_EQ_0_FIELD_HOMOMORPHISM,            *)
(* modules.ml), and s (x)_k K is a finite Hopf algebra over K, so step 3     *)
(* applies to it. Its K-points correspond to those of s                      *)
(* (HOPF_POINTS_BASE_CHANGE) and its rank is that of s                       *)
(* (MODULE_DIMENSION_BASE_CHANGE); s embeds in it, being flat over k         *)
(* (FIELD_TENSOR_RING_INL_INJECTIVE), so s is reduced too                    *)
(* (HOPF_ALGEBRA_CHAR_0). With an algebraic closure from                     *)
(* ALGEBRAIC_CLOSURE_EXISTS, every finite Hopf algebra over a field of       *)
(* characteristic 0 is reduced (HOPF_ALGEBRA_CHAR_0_REDUCED).                *)
(* ------------------------------------------------------------------------- *)

let FIELD_TENSOR_RING_INL_INJECTIVE = prove
 (`!k s t (h:A->B) (u:A->C) x y.
        field k /\ finite_algebra (k,s) h /\ field t /\
        ring_homomorphism(k,t) u /\
        x IN ring_carrier s /\ y IN ring_carrier s /\
        tensor_ring_inl (k,s,t) (h,u) x = tensor_ring_inl (k,s,t) (h,u) y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  SUBGOAL_THEN `flat_algebra (k,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[flat_algebra] THEN
    MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,s) (h:A->B))`;
                   `SND(algebra_module (k,s) (h:A->B))`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `free_module (k:A ring) (b:B->bool)`;
                         `algebra_module (k,s) (h:A->B)`]
      FLAT_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE;
                 FLAT_MODULE_FREE_MODULE; ISOMORPHIC_MODULE_FREE_MODULE_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k (algebra_module (k,k) (\x:A. x),
                           algebra_module (k,t) (u:A->C)) u /\
    (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\ u a = u b ==> a = b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP; RING_HOMOMORPHISM_ID];
      MP_TAC(ISPECL [`k:A ring`; `t:C ring`; `u:A->C`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL; ring_monomorphism]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`]
    ALGEBRA_ISOMORPHISM_TENSOR_RING_RID) THEN
  ASM_REWRITE_TAC[algebra_isomorphism; RING_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`;
                 `algebra_module (k,k) (\x:A. x)`;
                 `algebra_module (k,t) (u:A->C)`; `u:A->C`]
    FLAT_ALGEBRA_TENSOR_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`tensor_ring_inl (k,s,k) (h:A->B,(\x:A. x)) x`;
    `tensor_ring_inl (k,s,k) (h:A->B,(\x:A. x)) y`] o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!z:B. z IN ring_carrier s
          ==> tensor_module_map k
               (algebra_module (k,s) h,algebra_module (k,k) (\x:A. x))
               (algebra_module (k,s) h,algebra_module (k,t) (u:A->C))
               (\x:B. x) u (tensor_ring_inl (k,s,k) (h:A->B,(\x:A. x)) z) =
              tensor_ring_inl (k,s,t) (h,u) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN REWRITE_TAC[tensor_ring_inl] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `FST(algebra_module (k,s) (h:A->B))`;
      `SND(algebra_module (k,s) (h:A->B))`;
      `FST(algebra_module (k,k) (\x:A. x))`;
      `SND(algebra_module (k,k) (\x:A. x))`;
      `FST(algebra_module (k,s) (h:A->B))`;
      `SND(algebra_module (k,s) (h:A->B))`;
      `FST(algebra_module (k,t) (u:A->C))`;
      `SND(algebra_module (k,t) (u:A->C))`;
      `\x:B. x`; `u:A->C`] TENSOR_MODULE_MAP) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_ID;
                   MODULE_HOMOMORPHISM_ID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`z:B`; `ring_1 k:A`] o CONJUNCT2) THEN
    REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_1] THEN
    FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) o
      check (fun th -> concl th = `ring_homomorphism(k:A ring,t:C ring) u`));
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[tensor_ring_inl] THEN
    ASM_SIMP_TAC[MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE; RING_HOMOMORPHISM_ID;
                 RING_1];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let HOPF_ALGEBRA_CHAR_0 = prove
 (`!k s K (h:A->B) (u:A->D) d e i.
        field k /\ ring_char k = 0 /\ finite_algebra (k,s) h /\
        hopf_algebra (k,s) h (d,e,i) /\
        algebraically_closed_field K /\ ring_homomorphism(k,K) u
        ==> radical s {ring_0 s} = {ring_0 s} /\
            FINITE(hopf_points (k,s,K) (h,u)) /\
            CARD(hopf_points (k,s,K) (h,u)) =
            module_dimension k (algebra_module (k,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  SUBGOAL_THEN `ring_char (K:D ring) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_CHAR_EQ_0_FIELD_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `u:A->D`] THEN
    ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:D ring`; `tensor_ring (k:A ring,s:B ring,K:D ring) (h,u)`;
    `tensor_ring_inr (k:A ring,s:B ring,K:D ring) (h,u)`;
    `base_change_comul (k:A ring,s:B ring,K:D ring) (h,u) d`;
    `base_change_counit (k:A ring,s:B ring,K:D ring) (h,u) e`;
    `base_change_antipode (k:A ring,s:B ring,K:D ring) (h,u) i`]
   HOPF_ALGEBRA_ALGEBRAICALLY_CLOSED_CHAR_0) THEN
  ASM_SIMP_TAC[HOPF_ALGEBRA_BASE_CHANGE; FINITE_ALGEBRA_BASE_CHANGE_RIGHT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,s) (h:A->B))`;
                 `SND(algebra_module (k,s) (h:A->B))`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `K:D ring`; `h:A->B`; `u:A->D`;
                 `b:B->bool`] MODULE_DIMENSION_BASE_CHANGE) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `K:D ring`; `K:D ring`; `h:A->B`;
                 `u:A->D`; `\x:D. x`] HOPF_POINTS_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  SUBGOAL_THEN `(\x:D. x) o (u:A->D) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `hopf_points (k,s,K) (h,u) =
    IMAGE (\p:((B#D->A)->bool)->D. RESTRICTION (ring_carrier s)
                (p o tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u)))
          (hopf_points (K,tensor_ring (k,s,K) (h,u),K)
                       (tensor_ring_inr (k,s,K) (h,u),(\x:D. x)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `q:B->D` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      EXISTS_TAC
       `RESTRICTION (ring_carrier(tensor_ring (k:A ring,s:B ring,K:D ring)
                                              (h,u)))
                    (tensor_ring_lift (k,s,K,K) (h,u,u) (q,(\x:D. x)))` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:((B#D->A)->bool)->D` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p p'. p IN hopf_points (K,tensor_ring (k,s,K) (h,u),K)
                            (tensor_ring_inr (k,s,K) (h,u),(\x:D. x)) /\
           p' IN hopf_points (K,tensor_ring (k,s,K) (h,u),K)
                            (tensor_ring_inr (k,s,K) (h,u),(\x:D. x)) /\
           RESTRICTION (ring_carrier s)
             (p o tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u)) =
           RESTRICTION (ring_carrier s) (p' o tensor_ring_inl (k,s,K) (h,u))
           ==> p = p'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM((fun th ->
      MP_TAC(SPEC `p:((B#D->A)->bool)->D` th) THEN
      MP_TAC(SPEC `p':((B#D->A)->bool)->D` th)) o
      check (fun th -> is_forall(concl th) &&
                       fst(dest_var(fst(dest_forall(concl th)))) = "p")) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL
   [`\p:((B#D->A)->bool)->D. RESTRICTION (ring_carrier s)
           (p o tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u))`;
    `hopf_points (K,tensor_ring (k,s,K) (h,u),K)
                 (tensor_ring_inr (k:A ring,s:B ring,K:D ring) (h,u),
                  (\x:D. x))`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_NILRADICAL]] THEN
  REWRITE_TAC[SUBSET; IN_SING; RADICAL_0; IN_ELIM_THM; ring_nilpotent] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `K:D ring`; `h:A->B`;
                       `u:A->D`; `x:B`; `ring_0 s:B`]
    FIELD_TENSOR_RING_INL_INJECTIVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (k,s,K) (h,u))
      (tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]; ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
    check (fun th -> concl th =
     `ring_homomorphism(s,tensor_ring (k,s,K) (h,u))
        (tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u))`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `radical (tensor_ring (k:A ring,s:B ring,K:D ring) (h,u))
             {ring_0 (tensor_ring (k,s,K) (h,u))} =
     {ring_0 (tensor_ring (k,s,K) (h,u))}`)) THEN
  REWRITE_TAC[EXTENSION; IN_SING; RADICAL_0; IN_ELIM_THM; ring_nilpotent] THEN
  DISCH_THEN(MP_TAC o SPEC
             `tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u) x`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th ->
                 ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) o
      check (fun th -> concl th =
       `ring_homomorphism(s,tensor_ring (k,s,K) (h,u))
          (tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u))`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th =
       `ring_homomorphism(s,tensor_ring (k,s,K) (h,u))
          (tensor_ring_inl (k:A ring,s:B ring,K:D ring) (h,u))`))]);;

let HOPF_ALGEBRA_CHAR_0_REDUCED = prove
 (`!k s (h:A->B) d e i.
        field k /\ ring_char k = 0 /\ finite_algebra (k,s) h /\
        hopf_algebra (k,s) h (d,e,i)
        ==> radical s {ring_0 s} = {ring_0 s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:A#num`,`:B`]
         (ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INFINITE_CROSS_UNIV; num_INFINITE; le_c; IN_UNIV] THEN
    EXISTS_TAC `\a:A. (a,0)` THEN SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[algebraic_extension; field_extension] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:(A#num)ring` (X_CHOOSE_THEN `u:A->A#num`
      STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `K:(A#num)ring`; `h:A->B`;
                 `u:A->A#num`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_ALGEBRA_CHAR_0) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Cartier duals of finite free Hopf algebras (Waterhouse 2.4).              *)
(*                                                                           *)
(* For a Hopf algebra s over r (hopf.ml) with comultiplication d, counit e   *)
(* and antipode i, the functionals s* = dual_module r (algebra_module (r,s)  *)
(* h) form a ring under the convolution ph * ps = [ph,ps] o d, which is      *)
(* hopf_conv (r,s,r) (h,(\x. x)) d, with unit e. Associativity comes from    *)
(* coassociativity, checked on pure tensors of s (x) s (x) s, and the unit   *)
(* laws from the counit; commutativity needs s cocommutative                 *)
(* (hopf_cocommutative). The ring is cartier_ring (r,s) h (d,e), built with  *)
(* ring(...) as tensor_ring is (CARTIER_RING). None of this needs s finite   *)
(* free; that enters with the comultiplication of s*, the transpose of the   *)
(* multiplication of s, through (s (x) s)* = s* (x) s* (tensor.ml). The      *)
(* counit ph |-> ph(1) and the antipode ph |-> ph o i of s* are algebra      *)
(* maps; the second because the antipode of a cocommutative s is a coalgebra *)
(* map. The comultiplication is coassociative, checked through the triple    *)
(* tensor product of s*, and cocommutative since s is commutative, so s* is  *)
(* a cocommutative Hopf algebra over r, finite free of the same rank as s    *)
(* (CARTIER_DUAL_HOPF_ALGEBRA). The evaluation map identifies s with the     *)
(* dual s** of s* as Hopf algebras (CARTIER_BIDUAL).                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Functionals on tensor rings, and the convolution product on s*. A linear  *)
(* map on s (x) t is determined by its values on pure tensors                *)
(* (TENSOR_RING_LINEAR_EQ, algebras.ml), and the algebra module of           *)
(* tensor_ring (r,s,t) (h,k) is the tensor module of the algebra modules, so *)
(* the two duals coincide (TENSOR_RING_ALGEBRA_MODULE of algebras.ml,        *)
(* DUAL_TENSOR_RING). For ph and ps in s*, the linear lift [ph,ps] =         *)
(* tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (ph,ps) is a functional on       *)
(* s (x) s with x (x) y |-> ph(x) ps(y) (TENSOR_RING_LIFT_DUAL). Multiplying *)
(* z by inl a or inr a multiplies ph or ps by a, [ph,ps]((a (x) 1) z) =      *)
(* [ph',ps](z) for ph'(x) = ph(a x) and likewise on the right                *)
(* (TENSOR_RING_LIFT_DUAL_MUL_INL_INR); and in characteristic p, if u(x)^p = *)
(* u'(x^p) and v(x)^p = v'(x^p) for all x, then [u,v](z)^p = [u',v'](z^p)    *)
(* (TENSOR_RING_LIFT_DUAL_FROBENIUS). The convolution of ph and ps is its    *)
(* transpose along d (HOPF_CONV_DUAL_MODULE_MAP). Hence the convolution of   *)
(* functionals is a functional (HOPF_CONV_DUAL) and additive                 *)
(* (HOPF_CONV_DUAL_ADD). The counit e is a unit for it (HOPF_COUNIT_DUAL,    *)
(* HOPF_CONV_DUAL_COUNIT), and it is commutative when s is cocommutative     *)
(* (HOPF_CONV_DUAL_SYM).                                                     *)
(* ------------------------------------------------------------------------- *)

let DUAL_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> dual_module r (algebra_module (r,tensor_ring (r,s,t) (h,k))
                                          (tensor_ring_inl (r,s,t) (h,k) o h)) =
            dual_module r (tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DUAL_MODULE_SOURCE_EQ THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[]);;

let HOPF_CONV_DUAL_MODULE_MAP = prove
 (`!r s (h:A->B) d p q.
        hopf_conv (r,s,r) (h,(\x. x)) d p q =
        dual_module_map (algebra_module (r,s) h) d
          (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q))`,
  REWRITE_TAC[hopf_conv; dual_module_map; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP; o_DEF]);;

let TENSOR_RING_LIFT_DUAL = prove
 (`!r s t (h:A->B) (k:A->C) p q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,t) k)))
        ==> tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) IN
            group_carrier(FST(dual_module r
              (algebra_module (r,tensor_ring (r,s,t) (h,k))
                              (tensor_ring_inl (r,s,t) (h,k) o h)))) /\
            !x y. x IN ring_carrier s /\ y IN ring_carrier t
                  ==> tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q)
                        (module_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y) =
                      ring_mul r (p x) (q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DUAL_TENSOR_RING] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`; `p:B->A`; `q:C->A`]
    DUAL_TENSOR_LIFT) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; tensor_ring_lift; ALGEBRA_MODULE_ID;
               ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

let TENSOR_RING_LIFT_DUAL_MUL_INL_INR = prove
 (`!k (s:B ring) (h:A->B) p q a z.
     ring_homomorphism(k,s) h /\
     p IN group_carrier(FST(dual_module k (algebra_module (k,s) (h:A->B)))) /\
         q IN group_carrier(FST(dual_module k (algebra_module (k,s)
         (h:A->B)))) /\ a IN ring_carrier s /\ z IN ring_carrier(tensor_ring
         (k,s,s) (h:A->B,h))
     ==> tensor_ring_lift (k,s,s,k) (h:A->B,h,(\x:A. x)) (p,q) (ring_mul
         (tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inl (k,s,s) (h:A->B,h)
         (a:B)) z) = tensor_ring_lift (k,s,s,k) (h:A->B,h,(\x:A. x))
         (dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s (a:B))
         (p:B->A),q) z /\
         tensor_ring_lift (k,s,s,k) (h:A->B,h,(\x:A. x)) (p,q) (ring_mul
             (tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inr (k,s,s)
             (h:A->B,h) (a:B)) z) = tensor_ring_lift (k,s,s,k) (h:A->B,h,(\x:A.
             x)) (p,dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s
             (a:B)) (q:B->A)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (algebra_module (k,s) (h:A->B))` ASSUME_TAC THENL
      [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s
      (a:B)) (p:B->A) IN group_carrier(FST(dual_module k (algebra_module (k,s)
      (h:A->B)))) /\ dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul
      s (a:B)) (q:B->A) IN group_carrier(FST(dual_module k (algebra_module
      (k,s) (h:A->B))))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s) (h:A->B)`; `algebra_module
       (k,s) (h:A->B)`; `ring_mul s (a:B)`] DUAL_MODULE_MAP) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q:B->A`]
    TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
      `dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s (a:B))
      (p:B->A)`; `q:B->A`]
    TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
      `p:B->A`; `dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s
      (a:B)) (q:B->A)`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h))
      (tensor_ring_inl (k,s,s) (h:A->B,h) o h) /\
                tensor_ring_inl (k,s,s) (h:A->B,h) (a:B) IN
                    ring_carrier(tensor_ring (k,s,s) (h:A->B,h)) /\
                    tensor_ring_inr (k,s,s) (h:A->B,h) (a:B) IN
                    ring_carrier(tensor_ring (k,s,s) (h:A->B,h))`
                    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v. u IN ring_carrier s /\ v IN ring_carrier s
                      ==> ring_mul (tensor_ring (k,s,s) (h:A->B,h))
                          (tensor_ring_inl (k,s,s) (h:A->B,h) (a:B))
                          (module_tensor k (algebra_module (k,s)
                          (h:A->B),algebra_module (k,s) (h:A->B)) u v) =
                          module_tensor k (algebra_module (k,s)
                          (h:A->B),algebra_module (k,s) (h:A->B)) (ring_mul s a
                          u) v /\
                          ring_mul (tensor_ring (k,s,s) (h:A->B,h))
                              (tensor_ring_inr (k,s,s) (h:A->B,h) (a:B))
                              (module_tensor k (algebra_module (k,s)
                              (h:A->B),algebra_module (k,s) (h:A->B)) u v) =
                              module_tensor k (algebra_module (k,s)
                              (h:A->B),algebra_module (k,s) (h:A->B)) u
                              (ring_mul s a v)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING; tensor_ring_inl;
       tensor_ring_inr; TENSOR_RING_MUL_TENSOR;
                                       RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN ring_carrier s ==> dual_module_map (algebra_module
      (k,s) (h:A->B)) (ring_mul s (a:B)) (p:B->A) u = p(ring_mul s a u) /\
      dual_module_map (algebra_module (k,s) (h:A->B)) (ring_mul s (a:B))
      (q:B->A) u = q(ring_mul s a u)`
    ASSUME_TAC THENL
   [SIMP_TAC[dual_module_map; RESTRICTION; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `tensor_ring (k,s,s)
       (h:A->B,h)`; `tensor_ring_inl (k,s,s) (h:A->B,h) o h`;
                   `ring_mul (tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inl
                       (k,s,s) (h:A->B,h) (a:B))`; `tensor_ring_lift (k,s,s,k)
                       (h:A->B,h,(\x:A. x)) (p,q)`; `tensor_ring_lift (k,s,s,k)
                       (h:A->B,h,(\x:A. x)) (dual_module_map (algebra_module
                       (k,s) (h:A->B)) (ring_mul s (a:B)) (p:B->A),q)`]
      TENSOR_RING_DUAL_PULLBACK_EQ);
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `tensor_ring (k,s,s)
        (h:A->B,h)`; `tensor_ring_inl (k,s,s) (h:A->B,h) o h`;
                   `ring_mul (tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inr
                       (k,s,s) (h:A->B,h) (a:B))`; `tensor_ring_lift (k,s,s,k)
                       (h:A->B,h,(\x:A. x)) (p,q)`; `tensor_ring_lift (k,s,s,k)
                       (h:A->B,h,(\x:A. x)) (p,dual_module_map (algebra_module
                       (k,s) (h:A->B)) (ring_mul s (a:B)) (q:B->A))`]
      TENSOR_RING_DUAL_PULLBACK_EQ)] THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL] THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

let TENSOR_RING_LIFT_DUAL_FROBENIUS = prove
 (`!k (r:C ring) (g:A->C) p u v u' v' z.
     field k /\ prime p /\ ring_char k = p /\ ring_homomorphism(k,r) g /\
     u IN group_carrier(FST(dual_module k (algebra_module (k,r) (g:A->C)))) /\
         v IN group_carrier(FST(dual_module k (algebra_module (k,r)
         (g:A->C)))) /\ u' IN group_carrier(FST(dual_module k (algebra_module
         (k,r) (g:A->C)))) /\ v' IN group_carrier(FST(dual_module k
         (algebra_module (k,r) (g:A->C)))) /\
     (!x. x IN ring_carrier r ==> ring_pow k (u x) p = u' (ring_pow r x p)) /\
     (!x. x IN ring_carrier r ==> ring_pow k (v x) p = v' (ring_pow r x p)) /\
     z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g))
     ==> ring_pow k (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z)
         p = tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
         (tensor_ring (k,r,r) (g:A->C,g)) z p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) p = ring_0 k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,r,r) (g:A->C,g))
      (tensor_ring_inl (k,r,r) (g:A->C,g) o g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (tensor_ring (k,r,r) (g:A->C,g)) p = ring_0
      (tensor_ring (k,r,r) (g:A->C,g))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
                REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                                 th)]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    ALL_TAC] THEN
  MAP_EVERY (fun (p,q) ->
    MP_TAC(ISPECL [`k:A ring`; `r:C ring`; `r:C ring`; `g:A->C`; `g:A->C`; p;
        q] TENSOR_RING_LIFT_DUAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`u:C->A`,`v:C->A`; `u':C->A`,`v':C->A`] THEN
  SUBGOAL_THEN
   `(!z w. z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ w IN
       ring_carrier(tensor_ring (k,r,r) (g:A->C,g))
           ==> tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) (ring_add
               (tensor_ring (k,r,r) (g:A->C,g)) z w) = ring_add k
               (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z)
               (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) w)) /\
    (!a z. a IN ring_carrier k /\ z IN
     ring_carrier(tensor_ring (k,r,r) (g:A->C,g))
           ==> tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) (ring_mul
               (tensor_ring (k,r,r) (g:A->C,g)) ((tensor_ring_inl (k,r,r)
               (g:A->C,g) o g) a) z) = ring_mul k a (tensor_ring_lift (k,r,r,k)
               (g:A->C,g,(\x:A. x)) (u,v) z)) /\
    (!z. z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) ==> tensor_ring_lift
        (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,tensor_ring (k,r,r)
       (g:A->C,g)) (tensor_ring_inl (k,r,r) (g:A->C,g) o g)`; `tensor_ring_lift
       (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v)`] IN_DUAL_MODULE) THEN
    ANTS_TAC THENL [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL [FIRST_ASSUM
        ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z w. z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ w IN
       ring_carrier(tensor_ring (k,r,r) (g:A->C,g))
           ==> tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
               (ring_add (tensor_ring (k,r,r) (g:A->C,g)) z w) = ring_add k
               (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') z)
               (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') w)) /\
    (!a z. a IN ring_carrier k /\ z IN
     ring_carrier(tensor_ring (k,r,r) (g:A->C,g))
           ==> tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
               (ring_mul (tensor_ring (k,r,r) (g:A->C,g)) ((tensor_ring_inl
               (k,r,r) (g:A->C,g) o g) a) z) = ring_mul k a (tensor_ring_lift
               (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') z)) /\
    (!z. z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) ==> tensor_ring_lift
        (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') z IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,tensor_ring (k,r,r)
       (g:A->C,g)) (tensor_ring_inl (k,r,r) (g:A->C,g) o g)`; `tensor_ring_lift
       (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')`] IN_DUAL_MODULE) THEN
    ANTS_TAC THENL [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL [FIRST_ASSUM
        ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
    concl th = `ring_homomorphism(k,tensor_ring (k,r,r) (g:A->C,g))
        (tensor_ring_inl (k,r,r) (g:A->C,g) o g)`)) THEN
  SUBGOAL_THEN `tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) (ring_0
      (tensor_ring (k,r,r) (g:A->C,g))) IN ring_carrier k /\ tensor_ring_lift
      (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_0 (tensor_ring (k,r,r)
      (g:A->C,g))) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) (ring_0
      (tensor_ring (k,r,r) (g:A->C,g))) = ring_0 k /\ tensor_ring_lift
      (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_0 (tensor_ring (k,r,r)
      (g:A->C,g))) = ring_0 k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`ring_0 (k:A ring)`; `ring_0 (tensor_ring
         (k,r,r) (g:A->C,g))`] o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        fst(dest_var(fst(dest_forall(concl th)))) = "a" &&
        can (find_term (fun t -> t = `u:C->A`)) (concl th)));
      FIRST_ASSUM(MP_TAC o SPECL [`ring_0 (k:A ring)`; `ring_0 (tensor_ring
          (k,r,r) (g:A->C,g))`] o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        fst(dest_var(fst(dest_forall(concl th)))) = "a" &&
        can (find_term (fun t -> t = `u':C->A`)) (concl th)))] THEN
    REWRITE_TAC[RING_0; ASSUME `(tensor_ring_inl (k,r,r) (g:A->C,g) o g)
        (ring_0 k) = ring_0 (tensor_ring (k,r,r) (g:A->C,g))`] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_0; ASSUME `tensor_ring_lift (k,r,r,k)
        (g:A->C,g,(\x:A. x)) (u,v) (ring_0 (tensor_ring (k,r,r) (g:A->C,g))) IN
        ring_carrier k`;
             ASSUME `tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
                 (ring_0 (tensor_ring (k,r,r) (g:A->C,g))) IN ring_carrier k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!a. a IN ring_carrier k ==> (tensor_ring_inl (k,r,r)
      (g:A->C,g) o g) a IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g))) /\
                (!a. a IN ring_carrier k ==> ring_pow (tensor_ring (k,r,r)
                    (g:A->C,g)) ((tensor_ring_inl (k,r,r) (g:A->C,g) o g) a)
                    p = (tensor_ring_inl (k,r,r) (g:A->C,g) o g) (ring_pow k a
                    p)) /\
                ring_homomorphism(r,tensor_ring (k,r,r) (g:A->C,g))
                    (tensor_ring_inl (k,r,r) (g:A->C,g)) /\
                    ring_homomorphism(r,tensor_ring (k,r,r) (g:A->C,g))
                    (tensor_ring_inr (k,r,r) (g:A->C,g))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
         EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM((fun th -> MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) o
                  check (fun th ->
        concl th = `ring_homomorphism(k,tensor_ring (k,r,r) (g:A->C,g))
            (tensor_ring_inl (k,r,r) (g:A->C,g) o g)`)) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (tensor_ring (k,r,r) (g:A->C,g)) IN {z | z IN
      ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; RING_0] THEN ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z w. z IN {z | z IN ring_carrier(tensor_ring (k,r,r)
      (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A.
      x)) (u,v) z) p = tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
      (ring_pow (tensor_ring (k,r,r) (g:A->C,g)) z p)} /\ w IN {z | z IN
      ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)} ==> ring_add (tensor_ring (k,r,r)
      (g:A->C,g)) z w IN {z | z IN ring_carrier(tensor_ring (k,r,r)
      (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A.
      x)) (u,v) z) p = tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
      (ring_pow (tensor_ring (k,r,r) (g:A->C,g)) z p)}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD];
      ASM_SIMP_TAC[RING_ADD; RING_FRESHMAN_PRIME; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a z. a IN ring_carrier k /\ z IN {z | z IN
      ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)} ==> ring_mul (tensor_ring (k,r,r)
      (g:A->C,g)) ((tensor_ring_inl (k,r,r) (g:A->C,g) o g) a) z IN {z | z IN
      ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN {z | z IN ring_carrier(tensor_ring (k,r,r)
      (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A.
      x)) (u,v) z) p = tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
      (ring_pow (tensor_ring (k,r,r) (g:A->C,g)) z p)} ==> ring_neg
      (tensor_ring (k,r,r) (g:A->C,g)) z IN {z | z IN ring_carrier(tensor_ring
      (k,r,r) (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k)
      (g:A->C,g,(\x:A. x)) (u,v) z) p = tensor_ring_lift (k,r,r,k)
      (g:A->C,g,(\x:A. x)) (u',v') (ring_pow (tensor_ring (k,r,r) (g:A->C,g)) z
      p)}` ASSUME_TAC THENL
   [X_GEN_TAC `w:(C#C->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_neg (tensor_ring (k,r,r) (g:A->C,g)) w = ring_mul
        (tensor_ring (k,r,r) (g:A->C,g)) ((tensor_ring_inl (k,r,r) (g:A->C,g) o
        g) (ring_neg k (ring_1 k))) w` SUBST1_TAC THENL
     [SUBGOAL_THEN `(w:(C#C->A)->bool) IN ring_carrier(tensor_ring (k,r,r)
         (g:A->C,g))` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; MATCH_MP
          RING_HOMOMORPHISM_NEG th; RING_1]) o
        check (fun th -> concl th = `ring_homomorphism(k,tensor_ring (k,r,r)
            (g:A->C,g)) (tensor_ring_inl (k,r,r) (g:A->C,g) o g)`)) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LNEG; RING_MUL_LID];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier r /\ y IN ring_carrier r ==>
      module_tensor k (algebra_module (k,r) (g:A->C),algebra_module (k,r)
      (g:A->C)) x y IN {z | z IN ring_carrier(tensor_ring (k,r,r)
      (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A.
      x)) (u,v) z) p = tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v')
      (ring_pow (tensor_ring (k,r,r) (g:A->C,g)) z p)}` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `module_tensor k (algebra_module (k,r) (g:A->C),algebra_module
        (k,r) (g:A->C)) x y = ring_mul (tensor_ring (k,r,r) (g:A->C,g))
        (tensor_ring_inl (k,r,r) (g:A->C,g) x) (tensor_ring_inr (k,r,r)
        (g:A->C,g) y) /\
                  module_tensor k (algebra_module (k,r) (g:A->C),algebra_module
                      (k,r) (g:A->C)) (ring_pow r x p) (ring_pow r y p) =
                  ring_mul (tensor_ring (k,r,r) (g:A->C,g)) (tensor_ring_inl
                      (k,r,r) (g:A->C,g) (ring_pow r x p)) (tensor_ring_inr
                      (k,r,r) (g:A->C,g) (ring_pow r y p))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
      TENSOR_RING_MUL_INL_INR THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `tensor_ring_inl (k,r,r) (g:A->C,g) x IN
        ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ tensor_ring_inr (k,r,r)
        (g:A->C,g) y IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g))`
        STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
      `r:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MAP_EVERY (fun tm -> FIRST_ASSUM((fun th ->
        REWRITE_TAC[GSYM(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] (MATCH_MP
        RING_HOMOMORPHISM_POW th))] THEN NO_TAC ORELSE
          SIMP_TAC[GSYM(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] (MATCH_MP
              RING_HOMOMORPHISM_POW th)); ASSUME `(x:C) IN ring_carrier r`;
              ASSUME `(y:C) IN ring_carrier r`]) o
        check (fun th -> concl th = tm)))
     [`ring_homomorphism(r,tensor_ring (k,r,r) (g:A->C,g)) (tensor_ring_inl
         (k,r,r) (g:A->C,g))`; `ring_homomorphism(r,tensor_ring (k,r,r)
         (g:A->C,g)) (tensor_ring_inr (k,r,r) (g:A->C,g))`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> t = `ring_pow r (x:C) p`)) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    (SUBGOAL_THEN `!f:C->A. f IN
                   group_carrier(FST(dual_module k
                                     (algebra_module (k,r) (g:A->C))))
                         ==> !x. x IN ring_carrier r ==> f x IN ring_carrier k`
                           ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,r) (g:A->C)`; `f:C->A`]
           IN_DUAL_MODULE) THEN
    ANTS_TAC THENL [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL [FIRST_ASSUM
        ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW]);
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (FST(tensor_module k (algebra_module (k,r)
      (g:A->C),algebra_module (k,r) (g:A->C))),SND(tensor_module k
      (algebra_module (k,r) (g:A->C),algebra_module (k,r) (g:A->C)))) {z | z IN
      ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)}` ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:C ring`; `r:C ring`; `g:A->C`; `g:A->C`]
           TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `r:C ring`; `r:C ring`; `g:A->C`; `g:A->C`]
        TENSOR_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `w:(C#C->A)->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:(C#C->A)->bool) IN group_carrier(FST(tensor_module k
          (algebra_module (k,r) (g:A->C),algebra_module (k,r) (g:A->C))))`
          ASSUME_TAC THENL
       [UNDISCH_TAC `(w:(C#C->A)->bool) IN {z | z IN ring_carrier(tensor_ring
           (k,r,r) (g:A->C,g)) /\ ring_pow k (tensor_ring_lift (k,r,r,k)
           (g:A->C,g,(\x:A. x)) (u,v) z) p = tensor_ring_lift (k,r,r,k)
           (g:A->C,g,(\x:A. x)) (u',v') (ring_pow (tensor_ring (k,r,r)
           (g:A->C,g)) z p)}` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[TENSOR_RING];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `w:(C#C->A)->bool`] o check (fun th
          -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> t = `SND(tensor_module k (algebra_module (k,r)
            (g:A->C),algebra_module (k,r) (g:A->C)))`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ALGEBRA_MODULE] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`; `FST(algebra_module (k,r)
      (g:A->C))`; `SND(algebra_module (k,r) (g:A->C))`; `FST(algebra_module
      (k,r) (g:A->C))`; `SND(algebra_module (k,r) (g:A->C))`]
    MODULE_SPAN_MODULE_TENSOR)) THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(tensor_module k (algebra_module (k,r)
      (g:A->C),algebra_module (k,r) (g:A->C)))`; `SND(tensor_module k
      (algebra_module (k,r) (g:A->C),algebra_module (k,r) (g:A->C)))`;
      `{module_tensor k (algebra_module (k,r) (g:A->C),algebra_module (k,r)
      (g:A->C)) x y | x,y | x IN ring_carrier r /\ y IN ring_carrier r}`; `{z |
      z IN ring_carrier(tensor_ring (k,r,r) (g:A->C,g)) /\ ring_pow k
      (tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u,v) z) p =
      tensor_ring_lift (k,r,r,k) (g:A->C,g,(\x:A. x)) (u',v') (ring_pow
      (tensor_ring (k,r,r) (g:A->C,g)) z p)}`] MODULE_SPAN_MINIMAL) THEN
  ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `w:(C#C->A)->bool` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN GEN_REWRITE_TAC LAND_CONV
      [IN_ELIM_THM] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:C`
               (X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 && can (find_term (fun t -> t =
          `module_tensor k (algebra_module (k,r) (g:A->C),algebra_module (k,r)
          (g:A->C))`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(C#C->A)->bool`) THEN
  ASM_SIMP_TAC[GSYM TENSOR_RING] THEN SIMP_TAC[]);;

let DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,t) (h,k) f
        ==> module_homomorphism r
             (dual_module r (algebra_module (r,t) k),
              dual_module r (algebra_module (r,s) h))
             (dual_module_map (algebra_module (r,s) h) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DUAL_MODULE_MAP THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
               ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM]);;

let HOPF_CONV_DUAL = prove
 (`!r s (h:A->B) d p q.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d p q IN
            group_carrier(FST(dual_module r (algebra_module (r,s) h)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOPF_CONV_DUAL_MODULE_MAP] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `d:B->(B#B->A)->bool`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_SIMP_TAC[]);;

let HOPF_CONV_DUAL_ADD = prove
 (`!r s (h:A->B) d p q q'.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q' IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d p
              (group_mul(FST(dual_module r (algebra_module (r,s) h))) q q') =
            group_mul(FST(dual_module r (algebra_module (r,s) h)))
              (hopf_conv (r,s,r) (h,(\x. x)) d p q)
              (hopf_conv (r,s,r) (h,(\x. x)) d p q')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOPF_CONV_DUAL_MODULE_MAP] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `d:B->(B#B->A)->bool`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (FST(dual_module r (algebra_module (r:A ring,s:B ring) h)))
      q q' IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q':B->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`;
                 `group_mul (FST(dual_module r
                    (algebra_module (r:A ring,s:B ring) h))) q q'`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    DUAL_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
     (p,group_mul (FST(dual_module r (algebra_module (r:A ring,s:B ring) h)))
          q q') =
    group_mul (FST(dual_module r (tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,s) h))))
     (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q))
     (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q'))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                         `algebra_module (r:A ring,s:B ring) h`]
      DUAL_TENSOR_MODULE_EQ) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; GROUP_MUL; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE_APPLY) THEN
    MP_TAC(ISPECL [`r:A ring`;
      `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h)`] DUAL_MODULE_APPLY) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `algebra_module (r:A ring,s:B ring) h`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `p:B->A`] IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `q:B->A`] IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `q':B->A`] IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RING_ADD_LDISTRIB];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (is_comb o concl)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let HOPF_COUNIT_DUAL = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i)
        ==> RESTRICTION (ring_carrier s) e IN
            group_carrier(FST(dual_module r (algebra_module (r,s) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`; `\x:A. x`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINTS_COUNIT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; IN_HOPF_POINTS] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[GSYM ALGEBRA_MODULE_ID] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let HOPF_CONV_DUAL_COUNIT = prove
 (`!r s (h:A->B) d e i p.
        hopf_algebra (r,s) h (d,e,i) /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d
              (RESTRICTION (ring_carrier s) e) p = p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> tensor_ring_lift (r,s,s,s) (h,h,h) ((h:A->B) o (e:B->A),(\x. x))
              ((d:B->(B#B->A)->bool) x) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      free_in `hopf_conv (r:A ring,s:B ring,s) (h,h) (d:B->(B#B->A)->bool)
                 ((h:A->B) o (e:B->A)) (\x:B. x)` (concl th))) THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> ASSUME_TAC(GEN `x:B`
    (DISCH `x IN ring_carrier(s:B ring)` (MATCH_MP
      RING_HOMOMORPHISM_IN_CARRIER
      (CONJ th (ASSUME `x IN ring_carrier(s:B ring)`))))))
   [CONJUNCT1(REWRITE_RULE[algebra_homomorphism] (ASSUME
     `algebra_homomorphism (r,s,r) (h,(\x:A. x)) (e:B->A)`));
    CONJUNCT1(REWRITE_RULE[algebra_homomorphism] (ASSUME
     `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
        (h,tensor_ring_inl (r,s,s) (h,h) o (h:A->B))
        (d:B->(B#B->A)->bool)`))] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `p:B->A`] IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `algebra_homomorphism (r,s,s) (h,h) ((h:A->B) o (e:B->A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebra_homomorphism (r,s,r) (h,(\x:A. x)) (e:B->A)` THEN
    REWRITE_TAC[algebra_homomorphism; o_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `(h:A->B) o (e:B->A)`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `RESTRICTION (ring_carrier s) (e:B->A)`; `p:B->A`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
              (RESTRICTION (ring_carrier s) e,p) z =
            (p:B->A)(tensor_ring_lift (r,s,s,s) (h,h,h)
                      ((h:A->B) o (e:B->A),(\x. x)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                         `h:A->B`; `ring_module(r:A ring)`]
      TENSOR_RING_LINEAR_EQ) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
          (RESTRICTION (ring_carrier s) e,p) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX;
                   RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `algebra_module (r:A ring,s:B ring) h` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE; ETA_AX];
        UNDISCH_TAC
         `p IN group_carrier(FST(dual_module r
            (algebra_module (r:A ring,s:B ring) h)))` THEN
        ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM]];
      ASM_SIMP_TAC[RESTRICTION_DEFINED; o_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
  ASM_REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[HOPF_CONV_APPLY]);;

let HOPF_CONV_DUAL_SYM = prove
 (`!r s (h:A->B) d p q.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        hopf_cocommutative (r,s) h d /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d p q =
            hopf_conv (r,s,r) (h,(\x. x)) d q p`,
  REWRITE_TAC[hopf_cocommutative] THEN REPEAT STRIP_TAC THEN
  ASSUME_TAC(GEN `x:B` (DISCH `x IN ring_carrier(s:B ring)` (MATCH_MP
    RING_HOMOMORPHISM_IN_CARRIER (CONJ (CONJUNCT1(REWRITE_RULE
     [algebra_homomorphism] (ASSUME
     `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
        (h,tensor_ring_inl (r,s,s) (h,h) o (h:A->B))
        (d:B->(B#B->A)->bool)`)))
     (ASSUME `x IN ring_carrier(s:B ring)`))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`;
                 `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `h:A->B`;
                 `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`;
                 `tensor_ring_inr (r:A ring,s:B ring,s) (h,h)`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h,h)`]
    TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `q:B->A`; `p:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,p) z =
            tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q)
             (tensor_ring_lift (r,s,s,tensor_ring (r,s,s) (h,h))
               (h,h,tensor_ring_inl (r,s,s) (h,h) o (h:A->B))
               (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
               z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                         `h:A->B`; `ring_module(r:A ring)`]
      TENSOR_RING_LINEAR_EQ) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,p) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX;
                   RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `algebra_module (r,tensor_ring (r,s,s) (h,h))
                   (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o
                    (h:A->B))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE; ETA_AX];
        UNDISCH_TAC
         `tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q) IN
          group_carrier(FST(dual_module r
           (algebra_module (r,tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
        ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM;
                     RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]];
      ASM_SIMP_TAC[TENSOR_RING_MUL_INR_INL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                     `p:B->A`] IN_DUAL_MODULE) THEN
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                     `q:B->A`] IN_DUAL_MODULE) THEN
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                   RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[hopf_conv; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    free_in `tensor_ring_inr (r:A ring,s:B ring,s) (h,h)` (concl th) &&
    free_in `hopf_conv (r:A ring,s:B ring,tensor_ring (r,s,s) (h,h))`
            (concl th))) THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Associativity and the Cartier ring. The associativity isomorphism of      *)
(* tensor rings sends (x (x) y) (x) z to x (x) (y (x) z)                     *)
(* (TENSOR_RING_ASSOC_MODULE_TENSOR, algebras.ml), so it carries the lift    *)
(* [[ph,ps],ch] to [ph,[ps,ch]] (TENSOR_RING_LIFT_DUAL_ASSOC), and           *)
(* coassociativity makes the convolution associative (HOPF_CONV_DUAL_ASSOC). *)
(* It commutes with scalars (HOPF_CONV_DUAL_SMUL). For a cocommutative Hopf  *)
(* algebra, cartier_ring (r,s) h (d,e) is the ring on s* with the module     *)
(* addition and the convolution, with unit e (CARTIER_RING), and a |-> a e   *)
(* is its structure map r -> s* (RING_HOMOMORPHISM_CARTIER_RING). Over a     *)
(* field it is a nontrivial ring (CARTIER_RING_NONTRIVIAL).                  *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_LIFT_DUAL_ASSOC = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D) p q v.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,t) k))) /\
        v IN group_carrier(FST(dual_module r (algebra_module (r,u) m)))
        ==> !w. w IN ring_carrier(tensor_ring3 (r,s,t,u) (h,k,m))
                ==> tensor_ring_lift (r,s,tensor_ring (r,t,u) (k,m),r)
              (h,tensor_ring_inl (r,t,u) (k,m) o k,(\x. x))
              (p,tensor_ring_lift (r,t,u,r) (k,m,(\x. x)) (q,v))
              (tensor_ring_assoc (r,s,t,u) (h,k,m) w) =
            tensor_ring_lift (r,tensor_ring (r,s,t) (h,k),u,r)
              (tensor_ring_inl (r,s,t) (h,k) o h,m,(\x. x))
              (tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q),v) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_ring3] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h) /\
    ring_homomorphism(r,tensor_ring (r,t,u) (k,m))
      (tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `p:B->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `u:D ring`; `k:A->C`; `m:A->D`;
                 `q:C->A`; `v:D->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`; `u:D ring`;
    `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o h`; `m:A->D`;
    `tensor_ring_lift (r:A ring,s:B ring,t:C ring,r) (h,k,(\x. x)) (p,q)`;
    `v:D->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,t:C ring,u:D ring) (k,m)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,t:C ring,u:D ring) (k,m) o k`;
    `p:B->A`;
    `tensor_ring_lift (r:A ring,t:C ring,u:D ring,r) (k,m,(\x. x)) (q,v)`]
   TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `u:D ring`; `h:A->B`;
                 `k:A->C`; `m:A->D`] ALGEBRA_ISOMORPHISM_TENSOR_RING_ASSOC) THEN
  ASM_REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; GSYM o_ASSOC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (algebra_module (r,tensor_ring (r,tensor_ring (r,s,t) (h,k),u)
                          (tensor_ring_inl (r,s,t) (h,k) o h,m))
        (tensor_ring_inl (r:A ring,tensor_ring (r,s:B ring,t:C ring) (h,k),
                          u:D ring)
           (tensor_ring_inl (r,s,t) (h,k) o h,m:A->D) o
         tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h),ring_module r)
     (\w. tensor_ring_lift (r,s,tensor_ring (r,t,u) (k,m),r)
           (h,tensor_ring_inl (r,t,u) (k,m) o k,(\x. x))
           (p,tensor_ring_lift (r,t,u,r) (k,m,(\x. x)) (q,v))
           (tensor_ring_assoc (r,s,t,u) (h,k,m) w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `algebra_module (r,tensor_ring (r,s,tensor_ring (r,t,u) (k,m))
                                    (h,tensor_ring_inl (r,t,u) (k,m) o k))
        (tensor_ring_inl (r:A ring,s:B ring,tensor_ring (r,t:C ring,u:D ring)
                          (k,m)) (h,tensor_ring_inl (r,t,u) (k,m) o k) o
         h)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE; ETA_AX];
      UNDISCH_TAC
       `tensor_ring_lift (r,s,tensor_ring (r,t,u) (k,m),r)
          (h,tensor_ring_inl (r,t,u) (k,m) o k,(\x. x))
          (p,tensor_ring_lift (r,t,u,r) (k,m,(\x. x)) (q,v)) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,tensor_ring (r,t,u) (k,m))
                            (h,tensor_ring_inl (r,t,u) (k,m) o k))
          (tensor_ring_inl (r:A ring,s:B ring,
                            tensor_ring (r,t:C ring,u:D ring) (k,m))
             (h,tensor_ring_inl (r,t,u) (k,m) o k) o (h:A->B)))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM;
                   RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`; `u:D ring`;
    `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o h`; `m:A->D`;
    `ring_module(r:A ring)`] TENSOR_RING_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `tensor_ring_lift (r,tensor_ring (r,s,t) (h,k),u,r)
        (tensor_ring_inl (r,s,t) (h,k) o h,m,(\x. x))
        (tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q),v) IN
      group_carrier(FST(dual_module r
       (algebra_module (r,tensor_ring (r,tensor_ring (r,s,t) (h,k),u)
                          (tensor_ring_inl (r,s,t) (h,k) o h,m))
        (tensor_ring_inl (r:A ring,tensor_ring (r,s:B ring,t:C ring) (h,k),
                          u:D ring)
           (tensor_ring_inl (r,s,t) (h,k) o h,m:A->D) o
         tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h))))` THEN
    ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX;
                 RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
    ALL_TAC] THEN
  X_GEN_TAC `z:(B#C->A)->bool` THEN X_GEN_TAC `c:D` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r:A ring,tensor_ring (r,s:B ring,t:C ring) (h,k))
                    (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h)`;
    `tensor_ring_lift (r:A ring,s:B ring,t:C ring,r) (h,k,(\x. x)) (p,q)`]
    IN_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,u:D ring) m`; `v:D->A`]
    IN_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`; `p:B->A`]
    IN_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,t:C ring) k`; `q:C->A`]
    IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul r (tensor_ring_lift (r:A ring,s:B ring,t:C ring,r)
                 (h:A->B,k:A->C,(\x. x)) (p,q) (z:(B#C->A)->bool))
               ((v:D->A) c) =
    ring_mul r (v c) (tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) z)`
  SUBST1_TAC THENL [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `z IN ring_carrier(tensor_ring (r,s:B ring,t:C ring)
                                   (h:A->B,k:A->C))` THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `ring_module(r:A ring)`] TENSOR_RING_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`;
      `algebra_module (r,tensor_ring (r,s,t) (h,k))
         (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) o h)`;
      `tensor_module r
        (algebra_module (r,tensor_ring (r,s,t) (h,k))
           (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) o h),
         algebra_module (r,u:D ring) (m:A->D))`;
      `ring_module(r:A ring)`;
      `\z. module_tensor r
             (algebra_module (r,tensor_ring (r,s,t) (h,k))
               (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                  (h:A->B,k:A->C) o h),
              algebra_module (r,u:D ring) (m:A->D)) z (c:D)`;
      `\w. tensor_ring_lift (r,s,tensor_ring (r,t,u) (k,m),r)
            (h,tensor_ring_inl (r:A ring,t:C ring,u:D ring) (k,m) o k,(\x. x))
            (p:B->A,tensor_ring_lift (r,t,u,r) (k,m,(\x. x)) (q,v))
            (tensor_ring_assoc (r,s:B ring,t,u) (h:A->B,k:A->C,m:A->D) w)`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `algebra_module (r,tensor_ring (r,s,t) (h,k))
          (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) o h)`;
        `algebra_module (r,u:D ring) (m:A->D)`]
       MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
      MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r
          (algebra_module (r,tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                (h:A->B,k:A->C) o h),
           algebra_module (r,u:D ring) (m:A->D))`;
        `algebra_module (r,tensor_ring (r,tensor_ring (r,s,t) (h,k),u)
                             (tensor_ring_inl (r,s,t) (h,k) o h,m))
           (tensor_ring_inl (r:A ring,tensor_ring (r,s:B ring,t:C ring) (h,k),
                             u:D ring)
              (tensor_ring_inl (r,s,t) (h,k) o h,m:A->D) o
            tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h)`;
        `ring_module(r:A ring)`;
        `\w. tensor_ring_lift (r,s,tensor_ring (r,t,u) (k,m),r)
           (h,tensor_ring_inl (r:A ring,t:C ring,u:D ring) (k,m) o k,(\x. x))
           (p:B->A,tensor_ring_lift (r,t,u,r) (k,m,(\x. x)) (q,v))
           (tensor_ring_assoc (r,s:B ring,t,u) (h:A->B,k:A->C,m:A->D) w)`]
       MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`;
                       `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
                       `u:D ring`;
                       `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o h`;
                       `m:A->D`] TENSOR_RING_ALGEBRA_MODULE) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `ring_module(r:A ring)` THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,t) (h,k))
            (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
               (h:A->B,k:A->C) o h))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX];
      REWRITE_TAC[ring_module] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
      ASM_SIMP_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE]];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TENSOR_RING_ASSOC_MODULE_TENSOR;
                 TENSOR_RING_MODULE_TENSOR] THEN
    ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]]);;

let HOPF_CONV_DUAL_ASSOC = prove
 (`!r s (h:A->B) d e i p q t.
        hopf_algebra (r,s) h (d,e,i) /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        t IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d
              (hopf_conv (r,s,r) (h,(\x. x)) d p q) t =
            hopf_conv (r,s,r) (h,(\x. x)) d p
              (hopf_conv (r,s,r) (h,(\x. x)) d q t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_ALGEBRA_COASSOC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`; `p:B->A`; `q:B->A`; `t:B->A`]
    TENSOR_RING_LIFT_DUAL_ASSOC) THEN
  ASM_REWRITE_TAC[tensor_ring3] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
      (tensor_ring_inl (r,s:B ring,s) (h,h) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `p:B->A`; `q:B->A`] HOPF_CONV_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `q:B->A`; `t:B->A`] HOPF_CONV_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY (fun tm -> MP_TAC(ISPECL
     ([`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`] @ tm)
     TENSOR_RING_LIFT_DUAL) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [[`p:B->A`; `q:B->A`]; [`q:B->A`; `t:B->A`];
    [`hopf_conv (r,s,r) (h,(\x. x)) (d:B->(B#B->A)->bool) p q`; `t:B->A`];
    [`p:B->A`; `hopf_conv (r,s,r) (h,(\x. x)) (d:B->(B#B->A)->bool) q t`]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`; `h:A->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,r) (h,h,(\x. x)) (p,q)`; `t:B->A`]
   TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`; `p:B->A`;
    `tensor_ring_lift (r:A ring,s:B ring,s,r) (h,h,(\x. x)) (q,t)`]
   TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`; `s:B ring`;
    `h:A->B`; `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`;
    `h:A->B`; `d:B->(B#B->A)->bool`; `\x:B. x`] TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `h:A->B`; `h:A->B`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h`;
    `\x:B. x`; `d:B->(B#B->A)->bool`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun th -> ASSUME_TAC(GEN_ALL(DISCH `x IN ring_carrier
     (tensor_ring (r:A ring,s:B ring,s) (h,h))` (MATCH_MP
       RING_HOMOMORPHISM_IN_CARRIER (CONJ (CONJUNCT1(REWRITE_RULE
         [algebra_homomorphism] th))
       (ASSUME `x IN ring_carrier(tensor_ring (r:A ring,s:B ring,s)
                                    (h,h))`))))))
   [ASSUME `algebra_homomorphism
     (r,tensor_ring (r,s,s) (h,h),
      tensor_ring (r,tensor_ring (r,s,s) (h,h),s)
       (tensor_ring_inl (r,s,s) (h,h) o h,h))
     (tensor_ring_inl (r,s,s) (h,h) o h,
      tensor_ring_inl (r,tensor_ring (r,s,s) (h,h),s)
       (tensor_ring_inl (r,s,s) (h,h) o h,h) o
      tensor_ring_inl (r,s,s) (h,h) o (h:A->B))
     (tensor_ring_map (r,s,s,tensor_ring (r,s,s) (h,h),s)
       (h,h,tensor_ring_inl (r,s,s) (h,h) o h,h)
       ((d:B->(B#B->A)->bool),(\x. x)))`] THEN
  ASSUME_TAC(GEN `x:B` (DISCH `x IN ring_carrier(s:B ring)` (MATCH_MP
    RING_HOMOMORPHISM_IN_CARRIER (CONJ (CONJUNCT1(REWRITE_RULE
     [algebra_homomorphism] (ASSUME
     `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
        (h,tensor_ring_inl (r,s,s) (h,h) o (h:A->B))
        (d:B->(B#B->A)->bool)`)))
     (ASSUME `x IN ring_carrier(s:B ring)`))))) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
              (hopf_conv (r,s,r) (h,(\x. x)) d p q,t) z =
            tensor_ring_lift (r,tensor_ring (r,s,s) (h,h),s,r)
              (tensor_ring_inl (r,s,s) (h,h) o h,h,(\x. x))
              (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),t)
              (tensor_ring_map (r,s,s,tensor_ring (r,s,s) (h,h),s)
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,h)
                 ((d:B->(B#B->A)->bool),(\x. x)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                         `h:A->B`; `ring_module(r:A ring)`]
      TENSOR_RING_LINEAR_EQ) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
          (hopf_conv (r,s,r) (h,(\x. x)) (d:B->(B#B->A)->bool) p q,t) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `algebra_module (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),s)
                         (tensor_ring_inl (r,s,s) (h,h) o h,h))
         (tensor_ring_inl (r,tensor_ring (r,s,s) (h,h),s)
            (tensor_ring_inl (r,s,s) (h,h) o h,h) o
          tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[ETA_AX];
        UNDISCH_TAC
         `tensor_ring_lift (r,tensor_ring (r,s,s) (h,h),s,r)
            (tensor_ring_inl (r,s,s) (h,h) o h,h,(\x. x))
            (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),t) IN
          group_carrier(FST(dual_module r
           (algebra_module (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),s)
                             (tensor_ring_inl (r,s,s) (h,h) o h,h))
             (tensor_ring_inl (r,tensor_ring (r,s,s) (h,h),s)
                (tensor_ring_inl (r,s,s) (h,h) o h,h) o
              tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
        ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM;
                     RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]];
      ASM_SIMP_TAC[HOPF_CONV_APPLY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
              (p,hopf_conv (r,s,r) (h,(\x. x)) d q t) z =
            tensor_ring_lift (r,s,tensor_ring (r,s,s) (h,h),r)
              (h,tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
              (p,tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,t))
              (tensor_ring_map (r,s,s,s,tensor_ring (r,s,s) (h,h))
                 (h,h,h,tensor_ring_inl (r,s,s) (h,h) o h)
                 ((\x. x),(d:B->(B#B->A)->bool)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                         `h:A->B`; `ring_module(r:A ring)`]
      TENSOR_RING_LINEAR_EQ) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
          (p,hopf_conv (r,s,r) (h,(\x. x)) (d:B->(B#B->A)->bool) q t) IN
        group_carrier(FST(dual_module r
         (algebra_module (r,tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)))))` THEN
      ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM; ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `algebra_module (r,tensor_ring (r,s,tensor_ring (r,s,s) (h,h))
                         (h,tensor_ring_inl (r,s,s) (h,h) o h))
         (tensor_ring_inl (r,s,tensor_ring (r,s,s) (h,h))
            (h,tensor_ring_inl (r,s,s) (h,h) o h) o (h:A->B))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[ETA_AX];
        UNDISCH_TAC
         `tensor_ring_lift (r,s,tensor_ring (r,s,s) (h,h),r)
            (h,tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
            (p,tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,t)) IN
          group_carrier(FST(dual_module r
           (algebra_module (r,tensor_ring (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h))
             (tensor_ring_inl (r,s,tensor_ring (r,s,s) (h,h))
                (h,tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o h) o
              (h:A->B)))))` THEN
        ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM;
                     RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]];
      ASM_SIMP_TAC[HOPF_CONV_APPLY]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
  REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
    free_in `tensor_ring_assoc (r:A ring,s:B ring,s,s) (h,h,h)` (concl th) &&
    not(free_in `d:B->(B#B->A)->bool` (concl th))
    then ASM_SIMP_TAC[GSYM th] else failwith "") THEN
  ASM_SIMP_TAC[]);;

let HOPF_CONV_DUAL_SMUL = prove
 (`!r s (h:A->B) d a p q.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        a IN ring_carrier r /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,s,r) (h,(\x. x)) d
              (SND(dual_module r (algebra_module (r,s) h)) a p) q =
            SND(dual_module r (algebra_module (r,s) h)) a
              (hopf_conv (r,s,r) (h,(\x. x)) d p q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOPF_CONV_DUAL_MODULE_MAP] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r:A ring,s:B ring,s) (h,h)`;
    `h:A->B`; `tensor_ring_inl (r:A ring,s:B ring,s) (h,h) o (h:A->B)`;
    `d:B->(B#B->A)->bool`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a p IN
    group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `dual_module r (algebra_module (r:A ring,
                     s:B ring) h)`] MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `SND(dual_module r (algebra_module (r:A ring,s:B ring) h))
                    a p`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    DUAL_TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
     (SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a p,q) =
    SND(dual_module r (tensor_module r
          (algebra_module (r,s) h,algebra_module (r,s) h))) a
     (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                         `algebra_module (r:A ring,s:B ring) h`]
      DUAL_TENSOR_MODULE_EQ) THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (tensor_module r
       (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h))`]
      MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE;
                 MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE_APPLY) THEN
    MP_TAC(ISPECL [`r:A ring`;
      `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h)`] DUAL_MODULE_APPLY) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `algebra_module (r:A ring,s:B ring) h`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `p:B->A`] IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `q:B->A`] IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RING_MUL_ASSOC];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let cartier_ring = new_definition
 `cartier_ring (r:A ring,s:B ring) (h:A->B) (d:B->(B#B->A)->bool,e:B->A) =
    ring(group_carrier(FST(dual_module r (algebra_module (r,s) h))),
         group_id(FST(dual_module r (algebra_module (r,s) h))),
         RESTRICTION (ring_carrier s) e,
         group_inv(FST(dual_module r (algebra_module (r,s) h))),
         group_mul(FST(dual_module r (algebra_module (r,s) h))),
         hopf_conv (r,s,r) (h,(\x. x)) d)`;;

let CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> ring_carrier(cartier_ring (r,s) h (d,e)) =
            group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
            ring_0(cartier_ring (r,s) h (d,e)) =
            group_id(FST(dual_module r (algebra_module (r,s) h))) /\
            ring_1(cartier_ring (r,s) h (d,e)) =
            RESTRICTION (ring_carrier s) e /\
            ring_neg(cartier_ring (r,s) h (d,e)) =
            group_inv(FST(dual_module r (algebra_module (r,s) h))) /\
            ring_add(cartier_ring (r,s) h (d,e)) =
            group_mul(FST(dual_module r (algebra_module (r,s) h))) /\
            ring_mul(cartier_ring (r,s) h (d,e)) =
            hopf_conv (r,s,r) (h,(\x. x)) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl cartier_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM cartier_ring] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `abelian_group(FST(dual_module r (algebra_module (r:A ring,s:B ring) h)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `FST(dual_module r (algebra_module (r:A ring,s:B ring) h))`;
        `SND(dual_module r (algebra_module (r:A ring,s:B ring) h))`]
       MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID];
      ASM_REWRITE_TAC[];
      SIMP_TAC[GROUP_INV];
      SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[HOPF_CONV_DUAL];
      ASM_REWRITE_TAC[GSYM abelian_group];
      SIMP_TAC[GROUP_MUL_ASSOC];
      SIMP_TAC[GROUP_MUL_LID];
      SIMP_TAC[GROUP_MUL_LINV];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_DUAL_SYM THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC HOPF_CONV_DUAL_ASSOC THEN
      MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_DUAL_COUNIT THEN
      EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOPF_CONV_DUAL_ADD THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

let RING_HOMOMORPHISM_CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> ring_homomorphism (r,cartier_ring (r,s) h (d,e))
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARTIER_RING) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[RING_HOMOMORPHISM; SUBSET;
                                   FORALL_IN_IMAGE; th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASSUME_TAC(GEN `x:B` (DISCH `x IN ring_carrier(s:B ring)` (MATCH_MP
    RING_HOMOMORPHISM_IN_CARRIER (CONJ (CONJUNCT1(REWRITE_RULE
     [algebra_homomorphism] (ASSUME
     `algebra_homomorphism (r,s,r) (h,(\x:A. x)) (e:B->A)`)))
     (ASSUME `x IN ring_carrier(s:B ring)`))))) THEN
  SUBGOAL_THEN
   `module r (dual_module r (algebra_module (r:A ring,s:B ring) h))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)) =
            SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a
              (RESTRICTION (ring_carrier s) e)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE
     [ALGEBRA_MODULE; RING_ADDITIVE_GROUP]
     (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))]) THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL_LID THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE
     [ALGEBRA_MODULE; RING_ADDITIVE_GROUP]
     (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `a:A`; `RESTRICTION (ring_carrier s) (e:B->A)`;
      `SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) b
         (RESTRICTION (ring_carrier s) (e:B->A))`] HOPF_CONV_DUAL_SMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`;
      `SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) b
         (RESTRICTION (ring_carrier s) (e:B->A))`] HOPF_CONV_DUAL_COUNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL_GEN) THEN
    ASM_REWRITE_TAC[]]);;

let CARTIER_RING_NONTRIVIAL = prove
 (`!k (s:B ring) (h:A->B) d e i.
     field k /\ hopf_algebra (k,s) h (d,e,i) /\ hopf_cocommutative (k,s) h d
     ==> ~trivial_ring(cartier_ring (k,s) h (d,e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `trivial_ring(cartier_ring (k,s) (h:A->B) (d,e))` THEN
  ASM_SIMP_TAC[TRIVIAL_RING_10; MODULE_ALGEBRA_MODULE; DUAL_MODULE;
      RING_HOMOMORPHISM_ALGEBRA_STRUCTURE] THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B) /\ ring_homomorphism(s,k)
      (e:B->A)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra; algebra_homomorphism]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; DUAL_MODULE] THEN
  DISCH_THEN(MP_TAC o C AP_THM `ring_1 s:B`) THEN
  REWRITE_TAC[RESTRICTION; ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
              (ASSUME `ring_homomorphism(s,k) (e:B->A)`)] THEN
  MP_TAC(ISPEC `k:A ring` FIELD_IMP_NONTRIVIAL_RING) THEN
  ASM_REWRITE_TAC[TRIVIAL_RING_10]);;

(* ------------------------------------------------------------------------- *)
(* The counit and the antipode of s*. The counit ph |-> ph(1) is an algebra  *)
(* map s* -> r (ALGEBRA_HOMOMORPHISM_CARTIER_COUNIT). The algebra module of  *)
(* cartier_ring is s* itself: the same group, and the same scalars on the    *)
(* carrier (RING_ADDITIVE_GROUP_CARTIER_RING, CARTIER_RING_ALGEBRA_MODULE),  *)
(* so its dual is s** (DUAL_CARTIER_RING). Likewise a tensor module depends  *)
(* only on the groups and on the scalars on the carriers                     *)
(* (TENSOR_MODULE_SOURCE_EQ, tensor.ml). The antipode reverses the           *)
(* comultiplication (HOPF_ANTIPODE_COMUL, hopf.ml): d o i is the convolution *)
(* (inr o i) * (inl o i), which is (i (x) i) o swap o d, and                 *)
(* d o i = (i (x) i) o d when s is cocommutative                             *)
(* (HOPF_ANTIPODE_COMUL_COCOMMUTATIVE, hopf.ml). With the naturality of the  *)
(* lifts of functionals (TENSOR_RING_LIFT_DUAL_MAP), the transpose ph |-> ph *)
(* o f of a Hopf algebra map f: s -> s' of cocommutative Hopf algebras is an *)
(* algebra map of the Cartier rings (ALGEBRA_HOMOMORPHISM_CARTIER_DUAL_MAP), *)
(* and the transpose ph |-> ph o i is then an algebra map of s*              *)
(* (ALGEBRA_HOMOMORPHISM_CARTIER_ANTIPODE).                                  *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_CARTIER_COUNIT = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> algebra_homomorphism (r,cartier_ring (r,s) h (d,e),r)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\x. x))
             (\ph. ph (ring_1 s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARTIER_RING) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM;
                                   SUBSET; FORALL_IN_IMAGE; th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(s:B ring,r:A ring) e /\
    ring_homomorphism(s,tensor_ring (r,s,s) (h:A->B,h))
                     (d:B->(B#B->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 s IN group_carrier(FST(algebra_module (r:A ring,s:B ring) h))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `ph:B->A`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION; RING_1] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[DUAL_MODULE_APPLY];
    MAP_EVERY X_GEN_TAC [`ph:B->A`; `ps:B->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY; RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
      check (fun th -> rand(concl th) = `d:B->(B#B->A)->bool`)) THEN
    ASM_SIMP_TAC[TENSOR_RING] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `ph:B->A`; `ps:B->A`] TENSOR_RING_LIFT_DUAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[RING_1];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION; RING_1] THEN
    SUBGOAL_THEN `(e:B->A)(ring_1 s) = ring_1 r` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RID]]]);;

let RING_ADDITIVE_GROUP_CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> ring_additive_group(cartier_ring (r,s) h (d,e)) =
            FST(dual_module r (algebra_module (r,s) h))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CARTIER_RING) THEN
  SIMP_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP]);;

let CARTIER_RING_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> FST(algebra_module (r,cartier_ring (r,s) h (d,e))
                 (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) =
            FST(dual_module r (algebra_module (r,s) h)) /\
            (!a ph. a IN ring_carrier r /\
                    ph IN group_carrier(FST(dual_module r
                                              (algebra_module (r,s) h)))
                    ==> SND(algebra_module (r,cartier_ring (r,s) h (d,e))
                             (\a. RESTRICTION (ring_carrier s)
                                    (\x. ring_mul r a (e x)))) a ph =
                        SND(dual_module r (algebra_module (r,s) h)) a ph)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ADDITIVE_GROUP_CARTIER_RING) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARTIER_RING) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[ALGEBRA_MODULE; th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `ph:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)) =
    SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a
      (RESTRICTION (ring_carrier s) e)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      DUAL_MODULE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE
     [ALGEBRA_MODULE; RING_ADDITIVE_GROUP]
     (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
    `a:A`; `RESTRICTION (ring_carrier s) (e:B->A)`; `ph:B->A`]
    HOPF_CONV_DUAL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC HOPF_CONV_DUAL_COUNIT THEN
  EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[]);;

let DUAL_CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> dual_module r
             (algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) =
            dual_module r (dual_module r (algebra_module (r,s) h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DUAL_MODULE_SOURCE_EQ THEN
  MATCH_MP_TAC CARTIER_RING_ALGEBRA_MODULE THEN
  EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[]);;

let TENSOR_RING_LIFT_DUAL_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g p q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,s') h' /\ ring_homomorphism(r,t') k' /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s') h'))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,t') k')))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> tensor_ring_lift (r,s',t',r) (h',k',(\x. x)) (p,q)
                      (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z) =
                    tensor_ring_lift (r,s,t,r) (h,k,(\x. x))
                      (dual_module_map (algebra_module (r,s) h) f p,
                       dual_module_map (algebra_module (r,t) k) g q) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->D) x IN ring_carrier s') /\
    (!y. y IN ring_carrier t ==> (g:C->E) y IN ring_carrier t')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`;
                 `t':E ring`; `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`;
                 `f:B->D`; `g:C->E`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dual_module_map (algebra_module (r,s) h) (f:B->D) p IN
    group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B ring) h))) /\
    dual_module_map (algebra_module (r,t) k) (g:C->E) q IN
    group_carrier(FST(dual_module r (algebra_module (r:A ring,t:C ring) k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':D ring`; `h:A->B`;
                     `h':A->D`; `f:B->D`]
        DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM);
      MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `t':E ring`; `k:A->C`;
                     `k':A->E`; `g:C->E`]
        DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s':D ring`; `t':E ring`; `h':A->D`; `k':A->E`;
                 `p:D->A`; `q:E->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `dual_module_map (algebra_module (r:A ring,s) h) (f:B->D) p`;
                 `dual_module_map (algebra_module (r:A ring,t) k) (g:C->E) q`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `ring_module(r:A ring)`;
                 `tensor_ring_lift (r,s',t',r) (h',k',(\x:A. x))
                    (p:D->A,q:E->A) o
                  tensor_ring_map (r,s,t,s',t') (h,k,h',k')
                    (f:B->D,g:C->E)`;
                 `tensor_ring_lift (r,s,t,r) (h,k,(\x:A. x))
                   (dual_module_map (algebra_module (r,s) h) (f:B->D) p,
                    dual_module_map (algebra_module (r,t) k) (g:C->E) q)`]
    TENSOR_RING_LINEAR_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `algebra_module (r,tensor_ring (r,s',t') (h',k'))
                 (tensor_ring_inl (r:A ring,s':D ring,t':E ring) (h',k') o
                  (h':A->D))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
                   RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]];
    MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
                 RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RESTRICTION]]);;

let ALGEBRA_HOMOMORPHISM_CARTIER_DUAL_MAP = prove
 (`!k s s' (h:A->B) (h':A->C) d e i d' e' i' f.
        hopf_algebra (k,s) h (d,e,i) /\ hopf_cocommutative (k,s) h d /\
        hopf_algebra (k,s') h' (d',e',i') /\ hopf_cocommutative (k,s') h' d' /\
        hopf_homomorphism (k,s,s') (h,h') (d,d') f
        ==> algebra_homomorphism
             (k,cartier_ring (k,s') h' (d',e'),cartier_ring (k,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s') (\y. ring_mul k a (e' y))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul k a (e x))))
             (dual_module_map (algebra_module (k,s) h) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s':C ring`; `h:A->B`; `h':A->C`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `d':C->(C#C->A)->bool`; `e':C->A`; `i':C->C`; `f:B->C`]
    HOPF_HOMOMORPHISM_COUNIT_ANTIPODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_homomorphism] o
    check (fun th -> let f,_ = strip_comb(concl th) in
                     is_const f && fst(dest_const f) =
                       "hopf_homomorphism")) THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B) /\
                ring_homomorphism(k,s') (h':A->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':C ring`; `h':A->C`; `d':C->(C#C->A)->bool`;
                 `e':C->A`; `i':C->C`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s':C ring`; `h:A->B`;
                 `h':A->C`; `f:B->C`]
    DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (f:B->C) x IN ring_carrier s'`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> let f,_ = strip_comb(concl th) in
                       is_const f && fst(dest_const f) =
                         "module_homomorphism")) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`p:C->A`; `q:C->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[HOPF_CONV_DUAL_MODULE_MAP] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> (d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (k,s,s) (h,h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> MP_TAC(CONJUNCT1(REWRITE_RULE[algebra_homomorphism]
       (CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [hopf_algebra] th)))))) o
      check (fun th -> concl th = `hopf_algebra (k,s) (h:A->B) (d,e,i)`)) THEN
    MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `s':C ring`; `s':C ring`;
                 `h:A->B`; `h:A->B`; `h':A->C`; `h':A->C`; `f:B->C`; `f:B->C`;
                 `p:C->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `p1 = dual_module_map (algebra_module (k,s) (h:A->B))
              (f:B->C) p` THEN
  ABBREV_TAC `q1 = dual_module_map (algebra_module (k,s) (h:A->B))
              (f:B->C) q` THEN
  REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
              FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let ALGEBRA_HOMOMORPHISM_CARTIER_ANTIPODE = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> algebra_homomorphism
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (dual_module_map (algebra_module (r,s) h) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARTIER_RING) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM;
                                   SUBSET; FORALL_IN_IMAGE; th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_ANTIPODE_COMUL_COCOMMUTATIVE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_COUNIT_ANTIPODE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (i:B->B) x IN ring_carrier s) /\
    (!x. x IN ring_carrier s
         ==> (d:B->(B#B->A)->bool) x IN
             ring_carrier(tensor_ring (r,s,s) (h:A->B,h)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `i:B->B`] DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER);
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL);
    MAP_EVERY X_GEN_TAC [`p:B->A`; `q:B->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
    REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                  RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `dual_module_map (algebra_module (r,s) h) (i:B->B)
        (hopf_conv (r,s,r) (h,(\x:A. x)) d p q) x =
      hopf_conv (r:A ring,s:B ring,r) (h,(\x. x)) d p q (i x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                   RESTRICTION];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                   `s:B ring`; `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`;
                   `i:B->B`; `i:B->B`; `p:B->A`; `q:B->A`]
      TENSOR_RING_LIFT_DUAL_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The comultiplication of s*. When s has a finite basis, dual_tensor_map is *)
(* an isomorphism s* (x) s* = (s (x) s)* (tensor.ml), and cartier_comul      *)
(* (r,s) h ph is the element of s* (x) s* that it sends to the transpose of  *)
(* the multiplication of s at ph, the functional x (x) y |-> ph(xy)          *)
(* (DUAL_MODULE_MAP_MULTIPLICATION). CARTIER_COMUL gives these values and    *)
(* the uniqueness. The comultiplication is linear (CARTIER_COMUL_LINEAR) and *)
(* sends the unit e of s* to e (x) e (CARTIER_COMUL_COUNIT), and the tensor  *)
(* module of two copies of the Cartier ring is that of s*                    *)
(* (TENSOR_MODULE_CARTIER_RING). For its multiplicativity: multiplication by *)
(* an element is linear (MODULE_HOMOMORPHISM_ALGEBRA_MUL, modules.ml), so is *)
(* evaluation of functionals (MODULE_HOMOMORPHISM_DUAL_EVAL, modules.ml),    *)
(* and the lift [p,q] of two functionals is dual_tensor_map applied to       *)
(* p (x) q (TENSOR_RING_LIFT_DUAL_TENSOR_MAP).                               *)
(* ------------------------------------------------------------------------- *)

let DUAL_MODULE_MAP_MULTIPLICATION = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> module_homomorphism r
             (dual_module r (algebra_module (r,s) h),
              dual_module r (tensor_module r (algebra_module (r,s) h,
                                              algebra_module (r,s) h)))
             (dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)))) /\
            (!ph x y.
                x IN ring_carrier s /\ y IN ring_carrier s
                ==> dual_module_map
                      (algebra_module (r,tensor_ring (r,s,s) (h,h))
                                      (tensor_ring_inl (r,s,s) (h,h) o h))
                      (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)))
                      ph
                      (module_tensor r (algebra_module (r,s) h,
                                        algebra_module (r,s) h) x y) =
                    ph(ring_mul s x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                   `s:B ring`;
                   `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                   `h:A->B`;
                   `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
                      ((\x:B. x),(\x:B. x))`]
      DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE; DUAL_TENSOR_RING];
    ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RESTRICTION; TENSOR_RING_MODULE_TENSOR]]);;

let cartier_comul = new_definition
 `cartier_comul (r:A ring,s:B ring) (h:A->B) (ph:B->A) =
        @z. z IN group_carrier(FST(tensor_module r
                   (dual_module r (algebra_module (r,s) h),
                    dual_module r (algebra_module (r,s) h)))) /\
            dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h)
              z =
            dual_module_map
             (algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h))
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))) ph`;;

let CARTIER_COMUL = prove
 (`!r s (h:A->B) b ph.
        ring_homomorphism(r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> cartier_comul (r,s) h ph IN
            group_carrier(FST(tensor_module r
              (dual_module r (algebra_module (r,s) h),
               dual_module r (algebra_module (r,s) h)))) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                   ==> dual_tensor_map r
                         (algebra_module (r,s) h,algebra_module (r,s) h)
                         (cartier_comul (r,s) h ph)
                         (module_tensor r
                           (algebra_module (r,s) h,algebra_module (r,s) h)
                           x y) =
                       ph(ring_mul s x y)) /\
            (!z. z IN group_carrier(FST(tensor_module r
                        (dual_module r (algebra_module (r,s) h),
                         dual_module r (algebra_module (r,s) h)))) /\
                 (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                        ==> dual_tensor_map r
                              (algebra_module (r,s) h,algebra_module (r,s) h)
                              z
                              (module_tensor r
                                (algebra_module (r,s) h,
                                 algebra_module (r,s) h) x y) =
                            ph(ring_mul s x y))
                 ==> z = cartier_comul (r,s) h ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                 `s:B ring`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                 `h:A->B`;
                 `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
                    ((\x:B. x),(\x:B. x))`]
    DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE; DUAL_TENSOR_RING] THEN
  DISCH_THEN(MP_TAC o SPEC `ph:B->A` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier s /\ y IN ring_carrier s
          ==> dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x:B. x),(\x:B. x)))
               (ph:B->A)
               (module_tensor r (algebra_module (r:A ring,s:B ring) h,
                                 algebra_module (r,s) h) x y) =
              ph(ring_mul s x y)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RESTRICTION; TENSOR_RING_MODULE_TENSOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,s:B ring) h`; `b:B->bool`;
                 `b:B->bool`] MODULE_ISOMORPHISM_DUAL_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (dual_module r (algebra_module (r,s) h),
               dual_module r (algebra_module (r,s) h))))
        ==> (dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h)
               z =
             dual_module_map
              (algebra_module (r,tensor_ring (r,s,s) (h,h))
                              (tensor_ring_inl (r,s,s) (h,h) o h))
              (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x:B. x),(\x:B. x)))
              (ph:B->A) <=>
             !x y. x IN ring_carrier s /\ y IN ring_carrier s
                   ==> dual_tensor_map r
                         (algebra_module (r:A ring,s:B ring) h,
                          algebra_module (r,s) h) z
                         (module_tensor r (algebra_module (r,s) h,
                                           algebra_module (r,s) h) x y) =
                       ph(ring_mul s x y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                         `algebra_module (r:A ring,s:B ring) h`]
      DUAL_TENSOR_MODULE_EQ) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN group_carrier(FST(tensor_module r
              (dual_module r (algebra_module (r,s) h),
               dual_module r (algebra_module (r,s) h)))) /\
        dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h)
          z =
        dual_module_map
         (algebra_module (r,tensor_ring (r,s,s) (h,h))
                         (tensor_ring_inl (r,s,s) (h,h) o h))
         (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x:B. x),(\x:B. x)))
         (ph:B->A)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `dual_module_map
       (algebra_module (r,tensor_ring (r,s,s) (h,h))
                       (tensor_ring_inl (r,s,s) (h,h) o h))
       (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x:B. x),(\x:B. x)))
       (ph:B->A) IN
      IMAGE (dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                                algebra_module (r,s) h))
            (group_carrier(FST(tensor_module r
              (dual_module r (algebra_module (r,s) h),
               dual_module r (algebra_module (r,s) h)))))`
    MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM cartier_comul] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let CARTIER_COMUL_LINEAR = prove
 (`!r s (h:A->B) b.
        ring_homomorphism(r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> module_homomorphism r
             (dual_module r (algebra_module (r,s) h),
              tensor_module r (dual_module r (algebra_module (r,s) h),
                               dual_module r (algebra_module (r,s) h)))
             (cartier_comul (r,s) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring) h),
                      dual_module r (algebra_module (r,s) h))`;
    `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                     algebra_module (r,s) h))`;
    `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h)`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_DUAL_MODULE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_TENSOR_MAP THEN
    MAP_EVERY EXISTS_TAC [`b:B->bool`; `b:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(((B#B->A)->bool)->A)->((B->A)#(B->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    DUAL_MODULE_MAP_MULTIPLICATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
              MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(dual_module r (algebra_module (r:A ring,s:B ring) h))`;
    `SND(dual_module r (algebra_module (r:A ring,s:B ring) h))`;
    `FST(tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring) h),
                          dual_module r (algebra_module (r,s) h)))`;
    `SND(tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring) h),
                          dual_module r (algebra_module (r,s) h)))`;
    `(g:(((B#B->A)->bool)->A)->((B->A)#(B->A)->A)->bool) o
     dual_module_map
      (algebra_module (r,tensor_ring (r,s,s) (h,h))
                      (tensor_ring_inl (r,s,s) (h,h) o h))
      (tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
                        ((\x:B. x),(\x:B. x)))`;
    `cartier_comul (r:A ring,s:B ring) h`]
   MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                      algebra_module (r,s) h))` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `ph:B->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
      CARTIER_COMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[]]);;

let CARTIER_COMUL_COUNIT = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> cartier_comul (r,s) h (RESTRICTION (ring_carrier s) e) =
            module_tensor r (dual_module r (algebra_module (r,s) h),
                             dual_module r (algebra_module (r,s) h))
              (RESTRICTION (ring_carrier s) e)
              (RESTRICTION (ring_carrier s) e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`;
                 `RESTRICTION (ring_carrier s) (e:B->A)`] CARTIER_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,s:B ring) h`] DUAL_TENSOR_MAP) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RESTRICTION; RING_MUL] THEN
  CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [algebra_homomorphism] o
    check (fun th -> rand(concl th) = `e:B->A`)) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[]);;

let TENSOR_MODULE_CARTIER_RING = prove
 (`!r s (h:A->B) d e i.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d
        ==> tensor_module r
             (algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) =
            tensor_module r (dual_module r (algebra_module (r,s) h),
                             dual_module r (algebra_module (r,s) h)) /\
            module_tensor r
             (algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) =
            module_tensor r (dual_module r (algebra_module (r,s) h),
                             dual_module r (algebra_module (r,s) h)) /\
            tensor_lift r
             (algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              algebra_module (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) =
            (tensor_lift r (dual_module r (algebra_module (r,s) h),
                            dual_module r (algebra_module (r,s) h))
             :C group#(A->C->C)->((B->A)->(B->A)->C)->
              (((B->A)#(B->A)->A)->bool)->C)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CARTIER_RING_ALGEBRA_MODULE) THEN
  MATCH_MP_TAC TENSOR_MODULE_SOURCE_EQ THEN ASM_SIMP_TAC[]);;

let TENSOR_RING_LIFT_DUAL_TENSOR_MAP = prove
 (`!r s t (h:A->B) (k:A->C) p q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,t) k)))
        ==> tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) =
            dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,t) k)
             (module_tensor r (dual_module r (algebra_module (r,s) h),
                               dual_module r (algebra_module (r,t) k)) p q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                       `algebra_module (r:A ring,t:C ring) k`]
    DUAL_TENSOR_MODULE_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `p:B->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`] DUAL_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `dual_module r (algebra_module (r:A ring,t:C ring) k)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_DUAL_MODULE; DUAL_TENSOR_RING] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity of the transposed tensor map. Write D(x,y) for the       *)
(* product of (inl (x) inl)(d x) and (inr (x) inr)(d y) in (s (x) s) (x) (s  *)
(* (x) s). The lift [[p,q],[p',q']] of two lifts of functionals sends (inl   *)
(* (x) inl)(u) (inr (x) inr)(v) to [p,p'](u) [q,q'](v)                       *)
(* (TENSOR_RING_LIFT_DUAL_INTERCHANGE), a check on pure tensors in each      *)
(* variable that uses right multiplication too                               *)
(* (MODULE_HOMOMORPHISM_ALGEBRA_MUL_RIGHT, modules.ml). Lifts of functionals *)
(* are linear in each argument (TENSOR_RING_LIFT_DUAL_LINEAR, through        *)
(* MODULE_HOMOMORPHISM_EQ_ALT of modules.ml). Hence, for any algebra c whose *)
(* module is s* and whose product is the convolution, such as the Cartier    *)
(* ring, dual_tensor_map sends a product z w in c (x) c to the functional    *)
(* x (x) y |-> [dual_tensor_map z,dual_tensor_map w](D(x,y))                 *)
(* (DUAL_TENSOR_MAP_TENSOR_RING_MUL): it is multiplicative for the           *)
(* comultiplication of s (x) s.                                              *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_LIFT_DUAL_INTERCHANGE = prove
 (`!r s (h:A->B) p q p' q' u v.
        ring_homomorphism(r,s) h /\
        p IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        p' IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        q' IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        u IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
        v IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
             (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
              tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p',q'))
             (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                 u)
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                 v)) =
            ring_mul r (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,p') u)
                       (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,q') v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
                     (tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                    (tensor_ring_inl (r,s,s) (h,h) o h,
                     tensor_ring_inl (r,s,s) (h,h) o h))
     (tensor_ring_inl
       (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
       (tensor_ring_inl (r,s,s) (h,h) o h,tensor_ring_inl (r,s,s) (h,h) o h) o
      tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (tensor_ring_inl (r,s,s) (h:A->B,h)) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (tensor_ring_inr (r,s,s) (h:A->B,h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> tensor_ring_inl (r,s,s) (h,h) x IN
            ring_carrier(tensor_ring (r,s,s) (h:A->B,h)) /\
            tensor_ring_inr (r,s,s) (h,h) x IN
            ring_carrier(tensor_ring (r,s,s) (h:A->B,h))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`] TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   a; b] TENSOR_RING_LIFT_DUAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC)
   [`p:B->A`,`q:B->A`; `p':B->A`,`q':B->A`; `p:B->A`,`p':B->A`;
    `q:B->A`,`q':B->A`] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x)) (p,q)`;
    `tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x)) (p',q')`]
   TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`; f]
      IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    STRIP_TAC)
   [`p:B->A`; `q:B->A`; `p':B->A`; `q':B->A`] THEN
  SUBGOAL_THEN
   `!a b a' b'.
      a IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
      b IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
      a' IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
      b' IN ring_carrier(tensor_ring (r,s,s) (h,h))
      ==> ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                  tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h,
                                tensor_ring_inl (r,s,s) (h,h) o h))
           (module_tensor r
             (algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h),
              algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h)) a b)
           (module_tensor r
             (algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h),
              algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h)) a' b') =
          module_tensor r
             (algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h),
              algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h))
           (ring_mul (tensor_ring (r,s,s) (h,h)) a a')
           (ring_mul (tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)) b b')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                   `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                   `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                   `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`]
      TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
      (CONJUNCT2(CONJUNCT2 th))))]) THEN
    ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,p') z IN
            ring_carrier r /\
            tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x))
              (q,q') z IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B#B->A)->bool` THEN DISCH_TAC THEN
    MAP_EVERY (fun f ->
      MP_TAC(ISPECL [`r:A ring`;
        `algebra_module (r,tensor_ring (r,s,s) (h,h))
           (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`; f]
        IN_DUAL_MODULE))
     [`tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x)) (p,p')`;
      `tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x)) (q,q')`] THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x1 x2. x1 IN ring_carrier s /\ x2 IN ring_carrier s
       ==> !v. v IN ring_carrier(tensor_ring (r,s,s) (h,h))
               ==> tensor_ring_lift
                    (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
                    (tensor_ring_inl (r,s,s) (h,h) o h,
                     tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
                    (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
                     tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p',q'))
                    (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                             tensor_ring (r,s,s) (h,h))
                                  (tensor_ring_inl (r,s,s) (h,h) o h,
                                   tensor_ring_inl (r,s,s) (h,h) o h))
                      (tensor_ring_map
                        (r,s,s,tensor_ring (r,s,s) (h,h),
                         tensor_ring (r,s,s) (h,h))
                        (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                         tensor_ring_inl (r,s,s) (h,h) o h)
                        (tensor_ring_inl (r,s,s) (h,h),
                         tensor_ring_inl (r,s,s) (h,h))
                        (module_tensor r (algebra_module (r,s) h,
                                          algebra_module (r,s) h) x1 x2))
                      (tensor_ring_map
                        (r,s,s,tensor_ring (r,s,s) (h,h),
                         tensor_ring (r,s,s) (h,h))
                        (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                         tensor_ring_inl (r,s,s) (h,h) o h)
                        (tensor_ring_inr (r,s,s) (h,h),
                         tensor_ring_inr (r,s,s) (h,h)) v)) =
                   ring_mul r
                    (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,p')
                      (module_tensor r (algebra_module (r,s) h,
                                        algebra_module (r,s) h) x1 x2))
                    (tensor_ring_lift (r:A ring,s:B ring,s,r)
                       (h:A->B,h,(\x. x)) (q,q') v)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
      `ring_module(r:A ring)`;
      `\v. tensor_ring_lift
            (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
             tensor_ring (r,s,s) (h,h),r)
            (tensor_ring_inl (r,s,s) (h,h) o h,
             tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
            (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
             tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p',q'))
            (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                     tensor_ring (r,s,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h) o h,
                           tensor_ring_inl (r,s,s) (h,h) o h))
              (tensor_ring_map
                (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h)
                (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                (module_tensor r (algebra_module (r,s) h,
                                  algebra_module (r,s) h) x1 x2))
              (tensor_ring_map
                (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h)
                (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                v))`;
      `SND(dual_module r (algebra_module (r,tensor_ring (r,s,s) (h,h))
                           (tensor_ring_inl (r,s,s) (h,h) o h)))
         (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,p')
           (module_tensor r (algebra_module (r,s) h,algebra_module (r,s) h)
                          x1 x2))
         (tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x))
            (q,q'))`]
     TENSOR_RING_LINEAR_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`r:A ring`;
          `algebra_module (r,tensor_ring (r,s,s) (h,h))
             (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
          `algebra_module
            (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                              tensor_ring (r,s,s) (h,h))
                           (tensor_ring_inl (r,s,s) (h,h) o h,
                            tensor_ring_inl (r,s,s) (h,h) o h))
            (tensor_ring_inl
              (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h) o
             tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
          `ring_module(r:A ring)`;
          `\v. ring_mul (tensor_ring (r,tensor_ring (r:A ring,s:B ring,s)
                                                     (h:A->B,h),
                                       tensor_ring (r,s,s) (h,h))
                            (tensor_ring_inl (r,s,s) (h,h) o h,
                             tensor_ring_inl (r,s,s) (h,h) o h))
                (tensor_ring_map
                  (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                  (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                   tensor_ring_inl (r,s,s) (h,h) o h)
                  (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                  (module_tensor r (algebra_module (r,s) h,
                                    algebra_module (r,s) h) x1 x2))
                (tensor_ring_map
                  (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                  (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                   tensor_ring_inl (r,s,s) (h,h) o h)
                  (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                  v)`;
          `tensor_ring_lift
            (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
            (tensor_ring_inl (r,s,s) (h,h) o h,
             tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
            (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
             tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x))
               (p',q'))`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(BETA_RULE(ISPECL
           [`r:A ring`;
            `algebra_module (r,tensor_ring (r,s,s) (h,h))
               (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
            `algebra_module
              (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h,
                              tensor_ring_inl (r,s,s) (h,h) o h))
              (tensor_ring_inl
                (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h) o
               tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
            `algebra_module
              (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h,
                              tensor_ring_inl (r,s,s) (h,h) o h))
              (tensor_ring_inl
                (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h) o
               tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
            `tensor_ring_map
              (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h)
              (tensor_ring_inr (r,s,s) (h,h),
               tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h))`;
            `\w. ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                         tensor_ring (r,s,s) (h,h))
                              (tensor_ring_inl (r,s,s) (h,h) o h,
                               tensor_ring_inl (r,s,s) (h,h) o h))
                  (tensor_ring_map
                    (r,s,s,tensor_ring (r,s,s) (h,h),
                     tensor_ring (r,s,s) (h,h))
                    (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                     tensor_ring_inl (r,s,s) (h,h) o h)
                    (tensor_ring_inl (r,s,s) (h,h),
                     tensor_ring_inl (r,s,s) (h,h))
                    (module_tensor r (algebra_module (r,s) h,
                                      algebra_module (r:A ring,s:B ring) h)
                                   x1 x2)) w`]
           MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
            ASM_REWRITE_TAC[];
            MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MUL THEN
            ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR]];
          MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
          ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]];
        MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
        MP_TAC(ISPECL [`r:A ring`;
          `dual_module r (algebra_module (r,tensor_ring (r,s,s) (h,h))
             (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h))`]
          MODULE_SMUL_GEN) THEN
        ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE; RING_MUL;
                     TENSOR_RING_MODULE_TENSOR];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[TENSOR_RING_MUL_INL_INR; TENSOR_RING_MODULE_TENSOR;
                     DUAL_MODULE_APPLY; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                     RING_ADDITIVE_GROUP] THEN
        ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `t:(B#B->A)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:(B#B->A)->bool`) THEN
    ASM_SIMP_TAC[DUAL_MODULE_APPLY; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_map
             (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
             (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h)
             (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
             z IN
            ring_carrier(tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r,s,s) (h,h) o h)) /\
            tensor_ring_map
             (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
             (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h)
             (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
             z IN
            ring_carrier(tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r:A ring,s:B ring,s)
                                                     (h:A->B,h) o h))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
    `ring_module(r:A ring)`;
    `\u. tensor_ring_lift
          (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
           tensor_ring (r,s,s) (h,h),r)
          (tensor_ring_inl (r,s,s) (h,h) o h,
           tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
          (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
           tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p',q'))
          (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                   tensor_ring (r,s,s) (h,h))
                        (tensor_ring_inl (r,s,s) (h,h) o h,
                         tensor_ring_inl (r,s,s) (h,h) o h))
            (tensor_ring_map
              (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h)
              (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
              u)
            (tensor_ring_map
              (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h)
              (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
              v))`;
    `SND(dual_module r (algebra_module (r,tensor_ring (r,s,s) (h,h))
                         (tensor_ring_inl (r,s,s) (h,h) o h)))
       (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (q,q') v)
       (tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x))
          (p,p'))`]
   TENSOR_RING_LINEAR_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module (r,tensor_ring (r,s,s) (h,h))
           (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
        `algebra_module
          (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                            tensor_ring (r,s,s) (h,h))
                         (tensor_ring_inl (r,s,s) (h,h) o h,
                          tensor_ring_inl (r,s,s) (h,h) o h))
          (tensor_ring_inl
            (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
            (tensor_ring_inl (r,s,s) (h,h) o h,
             tensor_ring_inl (r,s,s) (h,h) o h) o
           tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
        `ring_module(r:A ring)`;
        `\u. ring_mul (tensor_ring (r,tensor_ring (r:A ring,s:B ring,s)
                                                   (h:A->B,h),
                                     tensor_ring (r,s,s) (h,h))
                          (tensor_ring_inl (r,s,s) (h,h) o h,
                           tensor_ring_inl (r,s,s) (h,h) o h))
              (tensor_ring_map
                (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h)
                (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                u)
              (tensor_ring_map
                (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h)
                (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                v)`;
        `tensor_ring_lift
          (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
          (tensor_ring_inl (r,s,s) (h,h) o h,
           tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
          (tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q),
           tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x. x))
             (p',q'))`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`r:A ring`;
          `algebra_module (r,tensor_ring (r,s,s) (h,h))
             (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
          `algebra_module
            (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                              tensor_ring (r,s,s) (h,h))
                           (tensor_ring_inl (r,s,s) (h,h) o h,
                            tensor_ring_inl (r,s,s) (h,h) o h))
            (tensor_ring_inl
              (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h) o
             tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
          `algebra_module
            (r,tensor_ring (r,tensor_ring (r,s,s) (h,h),
                              tensor_ring (r,s,s) (h,h))
                           (tensor_ring_inl (r,s,s) (h,h) o h,
                            tensor_ring_inl (r,s,s) (h,h) o h))
            (tensor_ring_inl
              (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
              (tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h) o
             tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`;
          `tensor_ring_map
            (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
            (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
             tensor_ring_inl (r,s,s) (h,h) o h)
            (tensor_ring_inl (r,s,s) (h,h),
             tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h))`;
          `\w. ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                            (tensor_ring_inl (r,s,s) (h,h) o h,
                             tensor_ring_inl (r,s,s) (h,h) o h)) w
                (tensor_ring_map
                  (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                  (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                   tensor_ring_inl (r,s,s) (h,h) o h)
                  (tensor_ring_inr (r,s,s) (h,h),
                   tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)) v)`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MUL_RIGHT THEN
          ASM_SIMP_TAC[]];
        MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]];
      MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
      MP_TAC(ISPECL [`r:A ring`;
        `dual_module r (algebra_module (r,tensor_ring (r,s,s) (h,h))
           (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h))`]
        MODULE_SMUL_GEN) THEN
      ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; DUAL_MODULE_APPLY;
                   MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                   RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_MUL]];
    DISCH_THEN(MP_TAC o SPEC `u:(B#B->A)->bool`) THEN
    ASM_SIMP_TAC[DUAL_MODULE_APPLY; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]]);;

let TENSOR_RING_LIFT_DUAL_LINEAR = prove
 (`!r s t (h:A->B) (k:A->C) z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> (!q. q IN group_carrier(FST(dual_module r (algebra_module (r,t) k)))
                 ==> module_homomorphism r
                      (dual_module r (algebra_module (r,s) h),ring_module r)
                      (\p. tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) z)) /\
            (!p. p IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
                 ==> module_homomorphism r
                      (dual_module r (algebra_module (r,t) k),ring_module r)
                      (\q. tensor_ring_lift (r,s,t,r) (h,k,(\x. x)) (p,q) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (algebra_module (r:A ring,s:B ring) h) /\
    module r (algebra_module (r:A ring,t:C ring) k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN group_carrier(FST(tensor_module r
          (algebra_module (r:A ring,s:B ring) h,
           algebra_module (r:A ring,t:C ring) k)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C ring)
                                    (h:A->B,k:A->C))` THEN
    ASM_SIMP_TAC[TENSOR_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `dual_module r (algebra_module (r:A ring,t:C ring) k)`]
    MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`] DUAL_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                   algebra_module (r:A ring,t:C ring) k)`;
                 `z:(B#C->A)->bool`] MODULE_HOMOMORPHISM_DUAL_EVAL) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `f:C->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
    EXISTS_TAC
     `(\F. F z) o dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                                    algebra_module (r:A ring,t:C ring) k) o
      (\p. module_tensor r (dual_module r (algebra_module (r,s) h),
                            dual_module r (algebra_module (r,t) k)) p f)`;
    X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
    EXISTS_TAC
     `(\F. F z) o dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                                    algebra_module (r:A ring,t:C ring) k) o
      module_tensor r (dual_module r (algebra_module (r,s) h),
                       dual_module r (algebra_module (r,t) k)) f`] THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; o_THM;
               TENSOR_RING_LIFT_DUAL_TENSOR_MAP] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `dual_module r (tensor_module r
                (algebra_module (r:A ring,s:B ring) h,
                 algebra_module (r:A ring,t:C ring) k))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tensor_module r
                (dual_module r (algebra_module (r:A ring,s:B ring) h),
                 dual_module r (algebra_module (r:A ring,t:C ring) k))` THEN
  ASM_SIMP_TAC[]);;

let DUAL_TENSOR_MAP_TENSOR_RING_MUL = prove
 (`!r s (h:A->B) d (c:(B->A)ring) u x y z w.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        ring_homomorphism(r,c) u /\
        FST(algebra_module (r,c) u) =
        FST(dual_module r (algebra_module (r,s) h)) /\
        (!a f. a IN ring_carrier r /\
               f IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
               ==> SND(algebra_module (r,c) u) a f =
                   SND(dual_module r (algebra_module (r,s) h)) a f) /\
        (!f g. f IN ring_carrier c /\ g IN ring_carrier c
               ==> ring_mul c f g = hopf_conv (r,s,r) (h,(\x. x)) d f g) /\
        x IN ring_carrier s /\ y IN ring_carrier s /\
        z IN ring_carrier(tensor_ring (r,c,c) (u,u)) /\
        w IN ring_carrier(tensor_ring (r,c,c) (u,u))
        ==> dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h)
             (ring_mul (tensor_ring (r,c,c) (u,u)) z w)
             (module_tensor r (algebra_module (r,s) h,algebra_module (r,s) h)
                            x y) =
            tensor_ring_lift
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
             (dual_tensor_map r
               (algebra_module (r,s) h,algebra_module (r,s) h) z,
              dual_tensor_map r
               (algebra_module (r,s) h,algebra_module (r,s) h) w)
             (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                 (d x))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                 (d y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
    d y IN ring_carrier(tensor_ring (r:A ring,s:B ring,s) (h:A->B,h))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h,
                              tensor_ring_inl (r,s,s) (h,h) o h))
         (tensor_ring_map
           (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
           (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
            tensor_ring_inl (r,s,s) (h,h) o h)
           (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
           ((d:B->(B#B->A)->bool) x))
         (tensor_ring_map
           (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
           (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
            tensor_ring_inl (r,s,s) (h,h) o h)
           (tensor_ring_inr (r,s,s) (h,h),
            tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h))
           (d y))` THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(c:(B->A)ring) =
    group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B ring) h)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `FST(algebra_module (r:A ring,c:(B->A)ring) u) =
      FST(dual_module r (algebra_module (r:A ring,s:B ring) h))` THEN
    REWRITE_TAC[ALGEBRA_MODULE] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_carrier:(B->A)group->(B->A)->bool`) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `algebra_module (r:A ring,c:(B->A)ring) u`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `algebra_module (r:A ring,c:(B->A)ring) u`]
    TENSOR_MODULE_SOURCE_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ
   (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`)
   (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`))) THEN
  STRIP_ASSUME_TAC(MATCH_MP MODULE_TENSOR_BILINEAR_GEN (CONJ
   (MATCH_MP MODULE_DUAL_MODULE
     (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`))
   (MATCH_MP MODULE_DUAL_MODULE
     (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`)))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,c,c) (u,u))
      (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u) /\
    ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
      (tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b a' b'.
      a IN ring_carrier c /\ b IN ring_carrier c /\
      a' IN ring_carrier c /\ b' IN ring_carrier c
      ==> ring_mul (tensor_ring (r,c,c) (u,u))
           (module_tensor r (dual_module r (algebra_module (r,s) h),
                             dual_module r (algebra_module (r,s) h)) a b)
           (module_tensor r (dual_module r (algebra_module (r,s) h),
                             dual_module r (algebra_module (r,s) h)) a' b') =
          module_tensor r (dual_module r (algebra_module (r,s) h),
                           dual_module r (algebra_module (r,s) h))
           (ring_mul c a a') (ring_mul (c:(B->A)ring) b b')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`;
                   `u:A->B->A`] TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
      (CONJUNCT2(CONJUNCT2 th))))]) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`;
                   `u:A->B->A`; `a:B->A`; `b:B->A`; `a':B->A`; `b':B->A`]
      TENSOR_RING_MUL_TENSOR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (algebra_module (r,tensor_ring (r,c,c) (u,u))
       (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u),
      dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                      algebra_module (r,s) h)))
     (dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (algebra_module (r:A ring,c:(B->A)ring) u,
                        algebra_module (r,c) u)`;
      `algebra_module (r,tensor_ring (r,c,c) (u,u))
         (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
      `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                       algebra_module (r,s) h))`;
      `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                          algebra_module (r,s) h)`]
     MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`;
                   `u:A->B->A`] TENSOR_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
          b IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
          ==> module_tensor r (dual_module r (algebra_module (r,s) h),
                               dual_module r (algebra_module (r,s) h)) a b IN
              ring_carrier(tensor_ring (r:A ring,c:(B->A)ring,c)
                                       (u:A->B->A,u))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`;
                   `u:A->B->A`] TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool)) IN
    ring_carrier(tensor_ring (r,tensor_ring (r,s,s) (h,h),
                               tensor_ring (r,s,s) (h,h))
                            (tensor_ring_inl (r,s,s) (h,h) o h,
                             tensor_ring_inl (r:A ring,s:B ring,s)
                                             (h:A->B,h) o h))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `s:B ring`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`] TENSOR_RING_MAP);
      MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `s:B ring`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`;
        `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`]
       TENSOR_RING_MAP)] THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
    SIMP_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (algebra_module (r,tensor_ring (r,c,c) (u,u))
       (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u),
      ring_module r)
     (\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                             algebra_module (r,s) h) z
           (module_tensor r (algebra_module (r,s) h,algebra_module (r,s) h)
                          x y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`;
      `algebra_module (r,tensor_ring (r,c,c) (u,u))
         (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
      `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                       algebra_module (r,s) h))`;
      `ring_module(r:A ring)`;
      `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                          algebra_module (r,s) h)`;
      `\F. F (module_tensor r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r,s) h) x y):A`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `algebra_module (r:A ring,s:B ring) h`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                 `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                 `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
                 `D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool)`]
    TENSOR_RING_LIFT_DUAL_LINEAR) THEN
  ASM_SIMP_TAC[DUAL_TENSOR_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
          b IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
          ==> !t. t IN ring_carrier(tensor_ring (r,c,c) (u,u))
                  ==> dual_tensor_map r
                       (algebra_module (r,s) h,algebra_module (r,s) h)
                       (ring_mul (tensor_ring (r,c,c) (u,u))
                         (module_tensor r
                           (dual_module r (algebra_module (r,s) h),
                            dual_module r (algebra_module (r,s) h)) a b) t)
                       (module_tensor r
                         (algebra_module (r,s) h,algebra_module (r,s) h) x y) =
                      tensor_ring_lift
                       (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
                       (tensor_ring_inl (r,s,s) (h,h) o h,
                        tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
                       (dual_tensor_map r
                         (algebra_module (r,s) h,algebra_module (r,s) h)
                         (module_tensor r
                           (dual_module r (algebra_module (r,s) h),
                            dual_module r (algebra_module (r,s) h)) a b),
                        dual_tensor_map r
                         (algebra_module (r:A ring,s:B ring) h,
                          algebra_module (r,s) h) t)
                       (D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`; `u:A->B->A`;
      `ring_module(r:A ring)`;
      `\t. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                              algebra_module (r,s) h)
            (ring_mul (tensor_ring (r,c:(B->A)ring,c) (u:A->B->A,u))
              (module_tensor r
                (dual_module r (algebra_module (r,s) h),
                 dual_module r (algebra_module (r,s) h)) a b) t)
            (module_tensor r (algebra_module (r,s) h,algebra_module (r,s) h)
                           x y)`;
      `\t. tensor_ring_lift
            (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
             tensor_ring (r,s,s) (h,h),r)
            (tensor_ring_inl (r,s,s) (h,h) o h,
             tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
            (dual_tensor_map r
              (algebra_module (r,s) h,algebra_module (r,s) h)
              (module_tensor r
                (dual_module r (algebra_module (r,s) h),
                 dual_module r (algebra_module (r,s) h)) a b),
             dual_tensor_map r
              (algebra_module (r,s) h,algebra_module (r,s) h) t)
            (D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool))`]
     TENSOR_RING_LINEAR_EQ) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`r:A ring`;
          `algebra_module (r,tensor_ring (r,c,c) (u,u))
             (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
          `algebra_module (r,tensor_ring (r,c,c) (u,u))
             (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
          `ring_module(r:A ring)`;
          `\t. ring_mul (tensor_ring (r,c:(B->A)ring,c) (u:A->B->A,u))
                (module_tensor r
                  (dual_module r (algebra_module (r:A ring,s:B ring) h),
                   dual_module r (algebra_module (r,s) h)) a b) t`;
          `\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                                  algebra_module (r,s) h) z
                (module_tensor r (algebra_module (r,s) h,
                                  algebra_module (r,s) h) x y)`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MUL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(BETA_RULE(ISPECL
         [`r:A ring`;
          `algebra_module (r,tensor_ring (r,c,c) (u,u))
             (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
          `dual_module r (tensor_module r
             (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h))`;
          `ring_module(r:A ring)`;
          `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                              algebra_module (r,s) h)`;
          `\G. tensor_ring_lift
                (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
                 tensor_ring (r,s,s) (h,h),r)
                (tensor_ring_inl (r,s,s) (h,h) o h,
                 tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
                (dual_tensor_map r
                  (algebra_module (r,s) h,algebra_module (r,s) h)
                  (module_tensor r
                    (dual_module r (algebra_module (r,s) h),
                     dual_module r (algebra_module (r,s) h)) a b),G)
                (D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool))`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[HOPF_CONV_DUAL; HOPF_CONV_APPLY; ALGEBRA_MODULE;
                     RING_ADDITIVE_GROUP] THEN
        ASM_SIMP_TAC[GSYM TENSOR_RING_LIFT_DUAL_TENSOR_MAP] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a:B->A`; `b:B->A`;
                       `x':B->A`; `y':B->A`;
                       `(d:B->(B#B->A)->bool) x`; `(d:B->(B#B->A)->bool) y`]
          TENSOR_RING_LIFT_DUAL_INTERCHANGE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
      DISCH_TAC THEN X_GEN_TAC `t:((B->A)#(B->A)->A)->bool` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:((B->A)#(B->A)->A)->bool`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`; `u:A->B->A`;
    `ring_module(r:A ring)`;
    `\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h)
          (ring_mul (tensor_ring (r,c:(B->A)ring,c) (u:A->B->A,u)) z w)
          (module_tensor r (algebra_module (r,s) h,algebra_module (r,s) h)
                         x y)`;
    `\z. tensor_ring_lift
          (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
           tensor_ring (r,s,s) (h,h),r)
          (tensor_ring_inl (r,s,s) (h,h) o h,
           tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
          (dual_tensor_map r
            (algebra_module (r,s) h,algebra_module (r,s) h) z,
           dual_tensor_map r
            (algebra_module (r,s) h,algebra_module (r,s) h) w)
          (D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool))`]
   TENSOR_RING_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module (r,tensor_ring (r,c,c) (u,u))
           (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
        `algebra_module (r,tensor_ring (r,c,c) (u,u))
           (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
        `ring_module(r:A ring)`;
        `\z. ring_mul (tensor_ring (r,c:(B->A)ring,c) (u:A->B->A,u)) z w`;
        `\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                                algebra_module (r,s) h) z
              (module_tensor r (algebra_module (r,s) h,
                                algebra_module (r,s) h) x y)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MUL_RIGHT THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module (r,tensor_ring (r,c,c) (u,u))
           (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
        `dual_module r (tensor_module r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h))`;
        `ring_module(r:A ring)`;
        `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h)`;
        `\F. tensor_ring_lift
              (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h),
               tensor_ring (r,s,s) (h,h),r)
              (tensor_ring_inl (r,s,s) (h,h) o h,
               tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
              (F,dual_tensor_map r
                  (algebra_module (r,s) h,algebra_module (r,s) h) w)
              (D:((((B#B->A)->bool)#((B#B->A)->bool)->A)->bool))`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `z:((B->A)#(B->A)->A)->bool`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The comultiplication is an algebra map. The multiplication m of s         *)
(* satisfies (m (x) m)(D(x,y)) = d(xy)                                       *)
(* (TENSOR_RING_MAP_MULTIPLICATION_COMUL, algebras.ml), so the lift of two   *)
(* transposes of m at D(x,y) is the convolution at xy                        *)
(* (DUAL_MODULE_MAP_MULTIPLICATION_COMUL). dual_tensor_map sends the         *)
(* comultiplication of ph to the transpose of m at ph                        *)
(* (CARTIER_COMUL_DUAL_TENSOR_MAP). With DUAL_TENSOR_MAP_TENSOR_RING_MUL and *)
(* the uniqueness in CARTIER_COMUL this gives D(ph * ps) = D ph * D ps       *)
(* (CARTIER_COMUL_MUL), and cartier_comul is an algebra map from the Cartier *)
(* ring to its tensor square (ALGEBRA_HOMOMORPHISM_CARTIER_COMUL).           *)
(* ------------------------------------------------------------------------- *)

let DUAL_MODULE_MAP_MULTIPLICATION_COMUL = prove
 (`!r s (h:A->B) d ph ps x y.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        ps IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        x IN ring_carrier s /\ y IN ring_carrier s
        ==> tensor_ring_lift
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),r)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,(\x. x))
             (dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))) ph,
              dual_module_map
               (algebra_module (r,tensor_ring (r,s,s) (h,h))
                               (tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))) ps)
             (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                 (d x))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                 (d y))) =
            hopf_conv (r,s,r) (h,(\x. x)) d ph ps (ring_mul s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
                     (tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
    d y IN ring_carrier(tensor_ring (r:A ring,s:B ring,s) (h:A->B,h))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
      `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`; f; f]
     TENSOR_RING_MAP) THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [algebra_homomorphism] o CONJUNCT1))
   [`tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `s:B ring`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`; `h:A->B`; `h:A->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
       ((\x:B. x),(\x:B. x))`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
       ((\x:B. x),(\x:B. x))`; `ph:B->A`; `ps:B->A`]
   TENSOR_RING_LIFT_DUAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[TENSOR_RING_MAP_MULTIPLICATION_COMUL; HOPF_CONV_APPLY;
               RING_MUL]);;

let CARTIER_COMUL_DUAL_TENSOR_MAP = prove
 (`!r s (h:A->B) b ph.
        ring_homomorphism(r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> dual_tensor_map r (algebra_module (r,s) h,algebra_module (r,s) h)
              (cartier_comul (r,s) h ph) =
            dual_module_map
             (algebra_module (r,tensor_ring (r,s,s) (h,h))
                             (tensor_ring_inl (r,s,s) (h,h) o h))
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))) ph`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                       `algebra_module (r:A ring,s:B ring) h`]
    DUAL_TENSOR_MODULE_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
    CARTIER_COMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    DUAL_MODULE_MAP_MULTIPLICATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ
   (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`)
   (ASSUME `module r (algebra_module (r:A ring,s:B ring) h)`))) THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[]);;

let CARTIER_COMUL_MUL = prove
 (`!r s (h:A->B) d e i b ph ps.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        ps IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> cartier_comul (r,s) h (hopf_conv (r,s,r) (h,(\x. x)) d ph ps) =
            ring_mul
             (tensor_ring (r,cartier_ring (r,s) h (d,e),
                             cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
             (cartier_comul (r,s) h ph) (cartier_comul (r,s) h ps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] th))
   [CARTIER_RING; RING_HOMOMORPHISM_CARTIER_RING;
    CARTIER_RING_ALGEBRA_MODULE; TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; f]
      CARTIER_COMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1))
   [`ph:B->A`; `ps:B->A`] THEN
  SUBGOAL_THEN
   `ring_carrier
     (tensor_ring (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
       ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
        (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))) =
    group_carrier(FST(tensor_module r
     (dual_module r (algebra_module (r:A ring,s:B ring) h),
      dual_module r (algebra_module (r,s) h))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`]
     TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`;
                 `hopf_conv (r,s,r) (h,(\x:A. x)) d (ph:B->A) ps`]
    CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HOPF_CONV_DUAL]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `x:B`; `y:B`; `cartier_comul (r:A ring,s:B ring) h ph`;
    `cartier_comul (r:A ring,s:B ring) h ps`]
   DUAL_TENSOR_MAP_TENSOR_RING_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; f]
      CARTIER_COMUL_DUAL_TENSOR_MAP))
   [`ph:B->A`; `ps:B->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[DUAL_MODULE_MAP_MULTIPLICATION_COMUL]);;

let ALGEBRA_HOMOMORPHISM_CARTIER_COMUL = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> algebra_homomorphism
             (r,cartier_ring (r,s) h (d,e),
              tensor_ring (r,cartier_ring (r,s) h (d,e),
                             cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              tensor_ring_inl
               (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) o
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] th))
   [CARTIER_RING; RING_HOMOMORPHISM_CARTIER_RING;
    TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`]
   TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun k -> ASSUME_TAC(el k (CONJUNCTS th)))
                                 [0; 2; 4]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`]
    CARTIER_COMUL_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
      CARTIER_COMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    MATCH_MP_TAC CARTIER_COMUL_COUNIT THEN
    MAP_EVERY EXISTS_TAC [`d:B->(B#B->A)->bool`; `i:B->B`; `b:B->bool`] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTIER_COMUL_MUL THEN
    MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; tensor_ring_inl] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)) =
      SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a
        (RESTRICTION (ring_carrier s) e)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
        DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE
       [ALGEBRA_MODULE; RING_ADDITIVE_GROUP]
       (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))]) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION_DEFINED];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOPF_COUNIT_DUAL) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `RESTRICTION (ring_carrier s) (e:B->A)`]
      o CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `cartier_comul (r:A ring,s:B ring) h`))
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_COMUL_COUNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                   `dual_module r (algebra_module (r:A ring,s:B ring) h)`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* The counit and antipode laws of s*. dual_tensor_map is linear on the      *)
(* algebra module of c (x) c for an algebra c whose module is s*             *)
(* (DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM), and m o (f (x) g) = [f,g] for *)
(* algebra maps f and g of s (TENSOR_RING_LIFT_MULTIPLICATION_MAP,           *)
(* algebras.ml). The pairing principle: if f and g are algebra maps of the   *)
(* Cartier ring with (f p * g q)(x) = [p,q](w) for all functionals p and q,  *)
(* then the convolution of f and g at ph takes the value ph(m w) at x        *)
(* (CARTIER_HOPF_CONV_PAIRING). With w = 1 (x) x, x (x) 1, (i (x) 1)(d x)    *)
(* and (1 (x) i)(d x), the counit and antipode laws of s give those of s*    *)
(* (CARTIER_DUAL_COUNIT_ANTIPODE).                                           *)
(* ------------------------------------------------------------------------- *)

let DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM = prove
 (`!r s (h:A->B) (c:(B->A)ring) u.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,c) u /\
        FST(algebra_module (r,c) u) =
        FST(dual_module r (algebra_module (r,s) h)) /\
        (!a f. a IN ring_carrier r /\
               f IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
               ==> SND(algebra_module (r,c) u) a f =
                   SND(dual_module r (algebra_module (r,s) h)) a f)
        ==> module_homomorphism r
             (algebra_module (r,tensor_ring (r,c,c) (u,u))
                (tensor_ring_inl (r,c,c) (u,u) o u),
              dual_module r (tensor_module r (algebra_module (r,s) h,
                                              algebra_module (r,s) h)))
             (dual_tensor_map r (algebra_module (r,s) h,
                                 algebra_module (r,s) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `algebra_module (r:A ring,c:(B->A)ring) u`;
                 `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
                 `algebra_module (r:A ring,c:(B->A)ring) u`]
    TENSOR_MODULE_SOURCE_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (algebra_module (r:A ring,c:(B->A)ring) u,
                      algebra_module (r,c) u)`;
    `algebra_module (r,tensor_ring (r,c,c) (u,u))
       (tensor_ring_inl (r:A ring,c:(B->A)ring,c) (u:A->B->A,u) o u)`;
    `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                     algebra_module (r,s) h))`;
    `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h)`]
   MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:(B->A)ring`; `c:(B->A)ring`; `u:A->B->A`;
                 `u:A->B->A`] TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[DUAL_TENSOR_MAP]);;

let CARTIER_HOPF_CONV_PAIRING = prove
 (`!r s (h:A->B) d e i b f g w ph x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        algebra_homomorphism
         (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
         ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
          (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) f /\
        algebra_homomorphism
         (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
         ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
          (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) g /\
        w IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\ x IN ring_carrier s /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        (!p q. p IN group_carrier(FST(dual_module r
                                        (algebra_module (r,s) h))) /\
               q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
               ==> ring_mul (cartier_ring (r,s) h (d,e)) (f p) (g q) x =
                   tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q) w)
        ==> hopf_conv
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h) f g ph x =
            ph(tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
    TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_carrier
     (tensor_ring (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
       ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
        (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))) =
    group_carrier(FST(tensor_module r
     (dual_module r (algebra_module (r:A ring,s:B ring) h),
      dual_module r (algebra_module (r,s) h)))) /\
    (w:(B#B->A)->bool) IN group_carrier(FST(tensor_module r
     (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
        `cartier_ring (r:A ring,s:B ring) h (d,e)`;
        `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
        `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`]
       TENSOR_RING) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
       TENSOR_RING) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `f:(B->A)->(B->A)`; `g:(B->A)->(B->A)`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `ring_module(r:A ring)`;
    `\z. tensor_ring_lift
          (r,cartier_ring (r:A ring,s:B ring) h (d,e),
           cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
          ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
          (f:(B->A)->(B->A),g) z (x:B)`;
    `\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h) z
          (w:(B#B->A)->bool)`]
   TENSOR_RING_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module
          (r,tensor_ring (r,cartier_ring (r,s) h (d,e),
                            cartier_ring (r,s) h (d,e))
              ((\a. RESTRICTION (ring_carrier s)
                     (\x. ring_mul r a ((e:B->A) x))),
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
          (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),
             cartier_ring (r,s) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) o
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))`;
        `algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e))
          (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`;
        `ring_module(r:A ring)`;
        `tensor_ring_lift
          (r,cartier_ring (r:A ring,s:B ring) h (d,e),
           cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
          ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
          (f:(B->A)->(B->A),g)`;
        `\F:B->A. F x`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
        MP_TAC(ISPECL
         [`r:A ring`; `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
          `algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e))
            (\a. RESTRICTION (ring_carrier s)
                   (\x. ring_mul r a ((e:B->A) x)))`;
          `ring_module(r:A ring)`; `\F:B->A. F x`]
         MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
        ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]];
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module
          (r,tensor_ring (r,cartier_ring (r,s) h (d,e),
                            cartier_ring (r,s) h (d,e))
              ((\a. RESTRICTION (ring_carrier s)
                     (\x. ring_mul r a ((e:B->A) x))),
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
          (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),
             cartier_ring (r,s) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) o
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))`;
        `dual_module r (tensor_module r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h))`;
        `ring_module(r:A ring)`;
        `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h)`;
        `\F. F (w:(B#B->A)->bool):A`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
        ASM_SIMP_TAC[MODULE_TENSOR_MODULE]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM TENSOR_RING_LIFT_DUAL_TENSOR_MAP]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cartier_comul (r:A ring,s:B ring) h ph`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
    CARTIER_COMUL_DUAL_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
    CARTIER_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
               RESTRICTION]);;

let CARTIER_DUAL_COUNIT_ANTIPODE = prove
 (`!r s (h:A->B) d e i b ph.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        ph IN ring_carrier(cartier_ring (r,s) h (d,e))
        ==> hopf_conv
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))) o
              (\ph. ph (ring_1 s))) (\x. x) ph = ph /\
            hopf_conv
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h) (\x. x)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))) o
              (\ph. ph (ring_1 s))) ph = ph /\
            hopf_conv
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h)
             (dual_module_map (algebra_module (r,s) h) i) (\x. x) ph =
            RESTRICTION (ring_carrier s)
              (\x. ring_mul r (ph (ring_1 s)) (e x)) /\
            hopf_conv
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (cartier_comul (r,s) h) (\x. x)
             (dual_module_map (algebra_module (r,s) h) i) ph =
            RESTRICTION (ring_carrier s)
              (\x. ring_mul r (ph (ring_1 s)) (e x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
    ALGEBRA_HOMOMORPHISM_CARTIER_COUNIT;
    ALGEBRA_HOMOMORPHISM_CARTIER_ANTIPODE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`]
    ALGEBRA_HOMOMORPHISM_CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ph IN group_carrier(FST(dual_module r
            (algebra_module (r:A ring,s:B ring) h)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (e:B->A) x IN ring_carrier r) /\
    (!x. x IN ring_carrier s ==> (i:B->B) x IN ring_carrier s) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s) /\
    (!x. x IN ring_carrier s
         ==> (d:B->(B#B->A)->bool) x IN
             ring_carrier(tensor_ring (r,s,s) (h,h)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> q IN EXTENSIONAL (ring_carrier s) /\
            (!x. x IN ring_carrier s ==> q x IN ring_carrier r) /\
            (!a. a IN ring_carrier r
                 ==> q((h:A->B) a) = ring_mul r a (q(ring_1 s)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:B->A` THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `q:B->A`] IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `ring_1 s:B`]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)) IN
            ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
                   `\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul r a ((e:B->A) x))`; `a:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a q. a IN ring_carrier r /\
          q IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
          ==> ring_mul (cartier_ring (r,s) h (d,e))
               (RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))) q =
              SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a q /\
              ring_mul (cartier_ring (r,s) h (d,e)) q
               (RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) =
              SND(dual_module r (algebra_module (r:A ring,s:B ring) h)) a q`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[ALGEBRA_MODULE] (ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
        CARTIER_RING_ALGEBRA_MODULE)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:A`; `q:B->A`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism
     (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
     ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
      (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
     ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))) o
      (\ph. ph (ring_1 s))) /\
    algebra_homomorphism
     (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
     ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
      (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
     (\x. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `\x:A. x`] THEN
    ASM_REWRITE_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. algebra_homomorphism
           (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
            (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) f /\
          algebra_homomorphism
           (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
            (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) g
          ==> hopf_conv
               (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
               (cartier_comul (r,s) h) f g ph IN
              group_carrier(FST(dual_module r
                (algebra_module (r:A ring,s:B ring) h))) /\
              hopf_conv
               (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
               (cartier_comul (r,s) h) f g ph IN EXTENSIONAL (ring_carrier s)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
      `cartier_comul (r:A ring,s:B ring) h`;
      `f:(B->A)->(B->A)`; `g:(B->A)->(B->A)`] HOPF_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [algebra_homomorphism]) THEN
    DISCH_THEN(MP_TAC o C MATCH_MP
      (ASSUME `ph IN ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))`)
      o MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier(s:B ring)` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`; `b:B->bool`;
      `(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) o
       (\ph:B->A. ph (ring_1 s))`; `\x:B->A. x`;
      `module_tensor r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h) (ring_1 s) x`;
      `ph:B->A`; `x:B`] CARTIER_HOPF_CONV_PAIRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_1] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[o_THM; DUAL_MODULE_APPLY; ALGEBRA_MODULE;
                   RING_ADDITIVE_GROUP; TENSOR_RING_LIFT_DUAL; RING_1];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_LIFT; ALGEBRA_HOMOMORPHISM_ID; RING_1;
                   RING_MUL_LID]];
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`; `b:B->bool`; `\x:B->A. x`;
      `(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) o
       (\ph:B->A. ph (ring_1 s))`;
      `module_tensor r (algebra_module (r:A ring,s:B ring) h,
                        algebra_module (r,s) h) x (ring_1 s)`;
      `ph:B->A`; `x:B`] CARTIER_HOPF_CONV_PAIRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_1] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[o_THM; DUAL_MODULE_APPLY; ALGEBRA_MODULE;
                   RING_ADDITIVE_GROUP; TENSOR_RING_LIFT_DUAL; RING_1] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_1];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_LIFT; ALGEBRA_HOMOMORPHISM_ID; RING_1;
                   RING_MUL_RID]];
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`; `b:B->bool`;
      `dual_module_map (algebra_module (r:A ring,s:B ring) h) (i:B->B)`;
      `\x:B->A. x`;
      `tensor_ring_map (r:A ring,s:B ring,s,s,s) (h:A->B,h,h,h)
         (i:B->B,(\x:B. x)) ((d:B->(B#B->A)->bool) x)`;
      `ph:B->A`; `x:B`] CARTIER_HOPF_CONV_PAIRING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                       `s:B ring`; `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`;
                     `i:B->B`; `\x:B. x`]
        TENSOR_RING_MAP) THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebra_homomorphism] o CONJUNCT1) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th]);
        REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
        CARTIER_RING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
      ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                     `s:B ring`; `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`;
                     `i:B->B`; `\x:B. x`; `p:B->A`; `q:B->A`]
        TENSOR_RING_LIFT_DUAL_MAP) THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      AP_THM_TAC THEN MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN
      SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
               RESTRICTION]];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_LIFT_MULTIPLICATION_MAP;
                   ALGEBRA_HOMOMORPHISM_ID] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                     `h:A->B`; `d:B->(B#B->A)->bool`; `i:B->B`; `\x:B. x`;
                     `x:B`] HOPF_CONV_APPLY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_MUL_AC; RING_1]];
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`; `e:B->A`;
      `i:B->B`; `b:B->bool`; `\x:B->A. x`;
      `dual_module_map (algebra_module (r:A ring,s:B ring) h) (i:B->B)`;
      `tensor_ring_map (r:A ring,s:B ring,s,s,s) (h:A->B,h,h,h)
         ((\x:B. x),i:B->B) ((d:B->(B#B->A)->bool) x)`;
      `ph:B->A`; `x:B`] CARTIER_HOPF_CONV_PAIRING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                       `s:B ring`; `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`;
                     `\x:B. x`; `i:B->B`]
        TENSOR_RING_MAP) THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebra_homomorphism] o CONJUNCT1) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th]);
        REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
        CARTIER_RING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
      ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                     `s:B ring`; `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`;
                     `\x:B. x`; `i:B->B`; `p:B->A`; `q:B->A`]
        TENSOR_RING_LIFT_DUAL_MAP) THEN
      ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      AP_THM_TAC THEN MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN
      SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
               RESTRICTION]];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_LIFT_MULTIPLICATION_MAP;
                   ALGEBRA_HOMOMORPHISM_ID] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                     `h:A->B`; `d:B->(B#B->A)->bool`; `\x:B. x`; `i:B->B`;
                     `x:B`] HOPF_CONV_APPLY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_MUL_AC; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the coassociativity of s*. A tensor product of modules with     *)
(* finite bases has a finite basis (TENSOR_MODULE_FINITE_BASIS, tensor.ml),  *)
(* so over a field the functionals f (x) g separate the points of M (x) N    *)
(* (TENSOR_DUAL_SEPARATES), and the lifts [p,q] those of s (x) t for finite  *)
(* algebras (TENSOR_RING_DUAL_SEPARATES, TENSOR_RING_DUAL_EQ). The pairing   *)
(* principle in general form: a linear functional L on the tensor square of  *)
(* the Cartier ring with L(p (x) q) = [p,q](w) for all functionals p and q   *)
(* takes the value ph(m w) at the comultiplication of ph                     *)
(* (CARTIER_COMUL_PAIRING). An element of the triple tensor product of s* is *)
(* determined by the values at (x (x) y) (x) w of its image under            *)
(* dual_tensor_map o (dual_tensor_map (x) 1) (TENSOR3_DUAL_SEPARATION), and  *)
(* on the triple tensor ring of the Cartier ring this evaluation is linear,  *)
(* with value dual_tensor_map z (x (x) y) g(w) at z (x) g                    *)
(* (CARTIER_TENSOR3_EVAL).                                                   *)
(* ------------------------------------------------------------------------- *)

let CARTIER_COMUL_PAIRING = prove
 (`!r s (h:A->B) d e i b L w ph.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        module_homomorphism r
         (algebra_module
           (r,tensor_ring (r,cartier_ring (r,s) h (d,e),
                             cartier_ring (r,s) h (d,e))
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
           (tensor_ring_inl
             (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) o
            (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))),
          ring_module r) L /\
        w IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
        ph IN group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
        (!p q. p IN group_carrier(FST(dual_module r
                                        (algebra_module (r,s) h))) /\
               q IN group_carrier(FST(dual_module r
                                        (algebra_module (r,s) h)))
               ==> L(module_tensor r
                      (dual_module r (algebra_module (r,s) h),
                       dual_module r (algebra_module (r,s) h)) p q) =
                   tensor_ring_lift (r,s,s,r) (h,h,(\x. x)) (p,q) w)
        ==> L(cartier_comul (r,s) h ph) =
            ph(tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
    TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(w:(B#B->A)->bool) IN group_carrier(FST(tensor_module r
     (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
     TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `cartier_ring (r:A ring,s:B ring) h (d,e)`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
    `ring_module(r:A ring)`;
    `L:(((B->A)#(B->A)->A)->bool)->A`;
    `\z. dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h) z
          (w:(B#B->A)->bool)`]
   TENSOR_RING_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`;
        `algebra_module
          (r,tensor_ring (r,cartier_ring (r,s) h (d,e),
                            cartier_ring (r,s) h (d,e))
              ((\a. RESTRICTION (ring_carrier s)
                     (\x. ring_mul r a ((e:B->A) x))),
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))))
          (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),
             cartier_ring (r,s) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))) o
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))`;
        `dual_module r (tensor_module r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r,s) h))`;
        `ring_module(r:A ring)`;
        `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,
                            algebra_module (r,s) h)`;
        `\F. F (w:(B#B->A)->bool):A`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
        ASM_SIMP_TAC[MODULE_TENSOR_MODULE]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM TENSOR_RING_LIFT_DUAL_TENSOR_MAP]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cartier_comul (r:A ring,s:B ring) h ph`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
    CARTIER_COMUL_DUAL_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
    CARTIER_COMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_carrier
     (tensor_ring (r,cartier_ring (r,s) h (d,e),cartier_ring (r,s) h (d,e))
       ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
        (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))) =
    group_carrier(FST(tensor_module r
     (dual_module r (algebra_module (r:A ring,s:B ring) h),
      dual_module r (algebra_module (r,s) h))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`;
      `\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))`]
     TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
    TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o GSYM o CONJUNCT1) THEN
  ASM_SIMP_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
               RESTRICTION]);;

let TENSOR3_DUAL_SEPARATION = prove
 (`!r (M:B group#(A->B->B)) b z1 z2.
        module r M /\ FINITE b /\ module_basis r M b /\
        z1 IN group_carrier(FST(tensor_module r
               (tensor_module r (dual_module r M,dual_module r M),
                dual_module r M))) /\
        z2 IN group_carrier(FST(tensor_module r
               (tensor_module r (dual_module r M,dual_module r M),
                dual_module r M))) /\
        (!x y w. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
                 w IN group_carrier(FST M)
                 ==> dual_tensor_map r (tensor_module r (M,M),M)
                      (tensor_module_map r
                        (tensor_module r (dual_module r M,dual_module r M),
                         dual_module r M)
                        (dual_module r (tensor_module r (M,M)),dual_module r M)
                        (dual_tensor_map r (M,M)) (\x. x) z1)
                      (module_tensor r (tensor_module r (M,M),M)
                        (module_tensor r (M,M) x y) w) =
                     dual_tensor_map r (tensor_module r (M,M),M)
                      (tensor_module_map r
                        (tensor_module r (dual_module r M,dual_module r M),
                         dual_module r M)
                        (dual_module r (tensor_module r (M,M)),dual_module r M)
                        (dual_tensor_map r (M,M)) (\x. x) z2)
                      (module_tensor r (tensor_module r (M,M),M)
                        (module_tensor r (M,M) x y) w))
        ==> z1 = z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `b:B->bool`; `b:B->bool`] TENSOR_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:((B#B->A)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `b:B->bool`; `b:B->bool`]
    MODULE_ISOMORPHISM_DUAL_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_module r (M:B group#(A->B->B),M)`;
                 `M:B group#(A->B->B)`; `k:((B#B->A)->bool)->bool`;
                 `b:B->bool`] MODULE_ISOMORPHISM_DUAL_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (dual_module r (M:B group#(A->B->B)),dual_module r M)`;
    `dual_module r (M:B group#(A->B->B))`;
    `dual_module r (tensor_module r (M:B group#(A->B->B),M))`;
    `dual_module r (M:B group#(A->B->B))`;
    `dual_tensor_map r (M:B group#(A->B->B),M)`; `\x:B->A. x`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_ID; MODULE_TENSOR_MODULE;
               MODULE_DUAL_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (tensor_module r
       (tensor_module r (dual_module r M,dual_module r M),dual_module r M),
      dual_module r (tensor_module r (tensor_module r (M,M),M)))
     (dual_tensor_map r (tensor_module r (M,M),M) o
      tensor_module_map r
       (tensor_module r (dual_module r M,dual_module r M),dual_module r M)
       (dual_module r (tensor_module r (M,M)),dual_module r M)
       (dual_tensor_map r (M,M)) (\x. x:B->A))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r
      (dual_module r (tensor_module r (M:B group#(A->B->B),M)),
       dual_module r M)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[o_THM] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `tensor_module r (M:B group#(A->B->B),M)`;
                       `M:B group#(A->B->B)`] DUAL_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE] THEN
  MAP_EVERY X_GEN_TAC [`u:(B#B->A)->bool`; `w:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_module r (M:B group#(A->B->B),M)`;
                 `M:B group#(A->B->B)`] MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `ring_module(r:A ring)`;
    `\u. dual_tensor_map r (tensor_module r (M:B group#(A->B->B),M),M)
          (tensor_module_map r
            (tensor_module r (dual_module r M,dual_module r M),
             dual_module r M)
            (dual_module r (tensor_module r (M,M)),dual_module r M)
            (dual_tensor_map r (M,M)) (\x. x) z1)
          (module_tensor r (tensor_module r (M,M),M) u (w:B))`;
    `\u. dual_tensor_map r (tensor_module r (M:B group#(A->B->B),M),M)
          (tensor_module_map r
            (tensor_module r (dual_module r M,dual_module r M),
             dual_module r M)
            (dual_module r (tensor_module r (M,M)),dual_module r M)
            (dual_tensor_map r (M,M)) (\x. x) z2)
          (module_tensor r (tensor_module r (M,M),M) u (w:B))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_RING_MODULE] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `tensor_module r (tensor_module r (M:B group#(A->B->B),M),M)`
    THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE];
    DISCH_THEN(MP_TAC o SPEC `u:(B#B->A)->bool`) THEN ASM_REWRITE_TAC[]]);;

let TENSOR_DUAL_SEPARATES = prove
 (`!k (M:B group#(A->B->B)) (N:C group#(A->C->C)) b c z.
        field k /\ module k M /\ module k N /\
        FINITE b /\ module_basis k M b /\ FINITE c /\ module_basis k N c /\
        z IN group_carrier(FST(tensor_module k (M,N))) /\
        (!f g. f IN group_carrier(FST(dual_module k M)) /\
               g IN group_carrier(FST(dual_module k N))
               ==> dual_tensor_map k (M,N)
                     (module_tensor k (dual_module k M,dual_module k N) f g) z =
                   ring_0 k)
        ==> z = group_id(FST(tensor_module k (M,N)))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `b:B->bool`; `c:C->bool`] TENSOR_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:((B#C->A)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
    [`k:A ring`; `FST(tensor_module k
                      (M:B group#(A->B->B),N:C group#(A->C->C)))`;
     `SND(tensor_module k (M:B group#(A->B->B),N:C group#(A->C->C)))`;
     `z:(B#C->A)->bool`] MODULE_FUNCTIONAL_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `FST(tensor_module k
                        (M:B group#(A->B->B),N:C group#(A->C->C)))`;
                   `SND(tensor_module k
                        (M:B group#(A->B->B),N:C group#(A->C->C)))`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `bb:((B#C->A)->bool)->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ff:((B#C->A)->bool)->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `b:B->bool`; `c:C->bool`]
                   MODULE_ISOMORPHISM_DUAL_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  ABBREV_TAC `ff' = RESTRICTION (group_carrier(FST(tensor_module k
                     (M:B group#(A->B->B),N:C group#(A->C->C)))))
                       (ff:((B#C->A)->bool)->A)` THEN
  SUBGOAL_THEN
   `(ff':((B#C->A)->bool)->A) IN
    group_carrier(FST(dual_module k
                      (tensor_module k
                       (M:B group#(A->B->B),N:C group#(A->C->C)))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
    EXPAND_TAC "ff'" THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> can (find_term ((=) `ff:((B#C->A)->bool)->A`))
             (concl th) &&
                       is_comb(concl th) && not(is_eq(concl th)))) THEN
    REWRITE_TAC[group_homomorphism; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; MODULE_SMUL_GEN;
                 MODULE_TENSOR_MODULE] THEN
    MP_TAC(MATCH_MP MODULE_SMUL_GEN (ISPECL [`k:A ring`; `M:B group#(A->B->B)`;
       `N:C group#(A->C->C)`] MODULE_TENSOR_MODULE)) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. u IN group_carrier(FST(tensor_module k
                               (dual_module k M,dual_module k N))) /\
        dual_tensor_map k (M:B group#(A->B->B),N:C group#(A->C->C)) u = ff'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(ff':((B#C->A)->bool)->A) IN
      group_carrier(FST(dual_module k
                        (tensor_module k
                         (M:B group#(A->B->B),N:C group#(A->C->C)))))` THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                       fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                         "IMAGE")) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `dual_module k (M:B group#(A->B->B))`;
                 `dual_module k (N:C group#(A->C->C))`;
                 `ring_module (k:A ring)`;
                 `\u. dual_tensor_map k
                  (M:B group#(A->B->B),N:C group#(A->C->C)) u z`;
                 `\u:((B->A)#(C->A)->A)->bool. group_id(FST(ring_module
                                                            (k:A ring)))`]
         MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
              `tensor_module k
               (dual_module k (M:B group#(A->B->B)),dual_module k
                (N:C group#(A->C->C)))`;
              `dual_module k (tensor_module k
                              (M:B group#(A->B->B),N:C group#(A->C->C)))`;
              `ring_module (k:A ring)`;
              `dual_tensor_map k (M:B group#(A->B->B),N:C group#(A->C->C))`;
              `dual_module_eval k
               (tensor_module k (M:B group#(A->B->B),N:C group#(A->C->C))) z`]
              MODULE_HOMOMORPHISM_COMPOSE) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
              IN_DUAL_MODULE_HOMOMORPHISM THEN
              ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
              MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
                  MODULE_HOMOMORPHISM_IN_CARRIER) THEN
                MAP_EVERY EXISTS_TAC [`k:A ring`;
                  `tensor_module k
                   (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
                ASM_SIMP_TAC[DUAL_MODULE_EVAL; MODULE_TENSOR_MODULE];
              ALL_TAC] THEN
      DISCH_TAC THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`;
          `FST(tensor_module k
               (dual_module k (M:B group#(A->B->B)),dual_module k
                (N:C group#(A->C->C))))`;
          `SND(tensor_module k
               (dual_module k (M:B group#(A->B->B)),dual_module k
                (N:C group#(A->C->C))))`;
          `FST(ring_module (k:A ring))`; `SND(ring_module (k:A ring))`;
          `dual_module_eval k
           (tensor_module k (M:B group#(A->B->B),N:C group#(A->C->C))) z o
           dual_tensor_map k (M:B group#(A->B->B),N:C group#(A->C->C))`;
          `\u. dual_tensor_map k (M:B group#(A->B->B),N:C group#(A->C->C)) u z`]
          MODULE_HOMOMORPHISM_EQ)) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; o_THM] THEN
        X_GEN_TAC `v:((B->A)#(C->A)->A)->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[dual_module_eval; RESTRICTION] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`;
          `tensor_module k
           (dual_module k (M:B group#(A->B->B)),dual_module k
            (N:C group#(A->C->C)))`] THEN
        ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_ZERO THEN
      REWRITE_TAC[MODULE_RING_MODULE];
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u:((B->A)#(C->A)->A)->bool`) THEN
  ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
UNDISCH_TAC
   `RESTRICTION (group_carrier(FST(tensor_module k
                                   (M:B group#(A->B->B),N:C group#(A->C->C)))))
      (ff:((B#C->A)->bool)->A) = ff'` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RESTRICTION] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let TENSOR_RING_DUAL_SEPARATES = prove
 (`!k s t (h:A->B) (g:A->C) z.
        field k /\ finite_algebra (k,s) h /\ finite_algebra (k,t) g /\
        z IN ring_carrier(tensor_ring (k,s,t) (h,g)) /\
        (!p q. p IN group_carrier(FST(dual_module k
                                      (algebra_module (k,s) h))) /\
               q IN group_carrier(FST(dual_module k (algebra_module (k,t) g)))
               ==> tensor_ring_lift (k,s,t,k) (h,g,(\x. x)) (p,q) z = ring_0 k)
        ==> z = ring_0(tensor_ring (k,s,t) (h,g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(?b. FINITE b /\ module_basis k (algebra_module (k,s) (h:A->B)) b) /\
    (?c. FINITE c /\ module_basis k (algebra_module (k,t) (g:A->C)) c)`
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                   (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,s) (h:A->B))`;
                     `SND(algebra_module (k,s) (h:A->B))`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS);
      MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,t) (g:A->C))`;
                     `SND(algebra_module (k,t) (g:A->C))`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS)] THEN
    ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s) (h:A->B)`;
                 `algebra_module (k,t) (g:A->C)`; `b:B->bool`; `c:C->bool`;
                 `z:(B#C->A)->bool`] TENSOR_DUAL_SEPARATES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(tensor_ring (k,s,t) (h:A->B,g:A->C))` THEN
      ASM_SIMP_TAC[TENSOR_RING];
      MAP_EVERY X_GEN_TAC [`p:B->A`; `q:C->A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:A->C`;
                     `p:B->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL_TENSOR_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[TENSOR_RING]]);;

let TENSOR_RING_DUAL_EQ = prove
 (`!k s t (h:A->B) (g:A->C) z z'.
        field k /\ finite_algebra (k,s) h /\ finite_algebra (k,t) g /\
        z IN ring_carrier(tensor_ring (k,s,t) (h,g)) /\
        z' IN ring_carrier(tensor_ring (k,s,t) (h,g)) /\
        (!p q. p IN group_carrier(FST(dual_module k
                                      (algebra_module (k,s) h))) /\
               q IN group_carrier(FST(dual_module k (algebra_module (k,t) g)))
               ==> tensor_ring_lift (k,s,t,k) (h,g,(\x. x)) (p,q) z =
                   tensor_ring_lift (k,s,t,k) (h,g,(\x. x)) (p,q) z')
        ==> z = z'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B) /\
                ring_homomorphism(k,t) (g:A->C)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[finite_algebra]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tensor_ring (k,s,t) (h:A->B,g:A->C)`;
                 `z:((B#C)->A)->bool`; `z':((B#C)->A)->bool`]
                   RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC TENSOR_RING_DUAL_SEPARATES THEN ASM_SIMP_TAC[RING_SUB] THEN
  MAP_EVERY X_GEN_TAC [`p:B->A`; `q:C->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:A->C`;
                 `p:B->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,s,t) (h,g))
                  (tensor_ring_inl (k,s,t) (h:A->B,g:A->C) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE; ring_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`z:((B#C)->A)->bool`; `z':((B#C)->A)->bool`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; group_div; GSYM ring_sub] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:B->A`; `q:C->A`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
                    "tensor_ring_lift"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) =
                    "group_homomorphism"))
        (concl th))) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[]);;

let CARTIER_TENSOR3_EVAL = prove
 (`!r s (h:A->B) d e i b x y w.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        x IN ring_carrier s /\ y IN ring_carrier s /\ w IN ring_carrier s
        ==> module_homomorphism r (algebra_module (r,tensor_ring (r,tensor_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h
            (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
            (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
            h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring
            (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B
            ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
            (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))),ring_module r) (\z. dual_tensor_map r (tensor_module r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h),algebra_module (r:A ring,s:B ring) h) (tensor_module_map r
            (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
            h),dual_module r (algebra_module (r:A ring,s:B ring)
            h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
            (dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring)
            h,algebra_module (r:A ring,s:B ring) h)),dual_module r
            (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h)) (\x:B->A. x) z) (module_tensor r (tensor_module r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h),algebra_module (r:A ring,s:B ring) h) (module_tensor r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h) x y) w)) /\
            (!z0 g. z0 IN ring_carrier(tensor_ring (r,cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))))) /\ g IN ring_carrier(cartier_ring (r:A
                ring,s:B ring) h (d,e))
                   ==> dual_tensor_map r (tensor_module r (algebra_module (r:A
                       ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
                       h),algebra_module (r:A ring,s:B ring) h)
                       (tensor_module_map r (tensor_module r (dual_module r
                       (algebra_module (r:A ring,s:B ring) h),dual_module r
                       (algebra_module (r:A ring,s:B ring) h)),dual_module r
                       (algebra_module (r:A ring,s:B ring) h)) (dual_module r
                       (tensor_module r (algebra_module (r:A ring,s:B ring)
                       h,algebra_module (r:A ring,s:B ring) h)),dual_module r
                       (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map
                       r (algebra_module (r:A ring,s:B ring) h,algebra_module
                       (r:A ring,s:B ring) h)) (\x:B->A. x) (module_tensor r
                       (algebra_module (r,tensor_ring (r,cartier_ring (r:A
                       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring)
                       h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
                       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
                       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
                       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
                       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
                       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
                       x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
                       ring_mul r a ((e:B->A) x)))),algebra_module
                       (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
                       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
                       x)))) z0 g)) (module_tensor r (tensor_module r
                       (algebra_module (r:A ring,s:B ring) h,algebra_module
                       (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B
                       ring) h) (module_tensor r (algebra_module (r:A ring,s:B
                       ring) h,algebra_module (r:A ring,s:B ring) h) x y) w) =
                       ring_mul r (dual_tensor_map r (algebra_module (r:A
                           ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
                           h) z0 (module_tensor r (algebra_module (r:A ring,s:B
                           ring) h,algebra_module (r:A ring,s:B ring) h) x y))
                           (g w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
      `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
       TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(r,tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_module r (dual_module r (algebra_module
      (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B ring)
      h))`; `algebra_module (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
      h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))`; `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
      `algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
      TENSOR_MODULE_SOURCE_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `cartier_ring (r:A
      ring,s:B ring) h (d,e)`; `tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`) (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`))) THEN
  SUBGOAL_THEN `module r (tensor_module r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h))` ASSUME_TAC THENL
      [ASM_SIMP_TAC[MODULE_TENSOR_MODULE]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ (ASSUME `module r
      (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h))`) (ASSUME `module r (algebra_module (r:A ring,s:B
      ring) h)`))) THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_module r (dual_module r (algebra_module
      (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B ring)
      h))`; `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
      `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h))`; `dual_module r (algebra_module
      (r:A ring,s:B ring) h)`; `dual_tensor_map r (algebra_module (r:A ring,s:B
      ring) h,algebra_module (r:A ring,s:B ring) h)`; `\x:B->A. x`]
      TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_DUAL_MODULE;
      MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(module_tensor r (tensor_module r (algebra_module (r:A ring,s:B
      ring) h,algebra_module (r:A ring,s:B ring) h),algebra_module (r:A
      ring,s:B ring) h) (module_tensor r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h) x y) w) IN
      group_carrier(FST(tensor_module r (tensor_module r (algebra_module (r:A
      ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h),algebra_module
      (r:A ring,s:B ring) h)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
       `algebra_module (r:A ring,s:B ring) h`] MODULE_TENSOR_BILINEAR_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `tensor_module r (algebra_module (r:A ring,s:B
        ring) h,algebra_module (r:A ring,s:B ring) h)`; `algebra_module (r:A
        ring,s:B ring) h`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `tensor_module r (tensor_module r (dual_module r
       (algebra_module (r:A ring,s:B ring) h),dual_module r (algebra_module
       (r:A ring,s:B ring) h)),dual_module r (algebra_module (r:A ring,s:B
       ring) h))`; `algebra_module (r,tensor_ring (r,tensor_ring
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))`; `ring_module(r:A ring)`; `\z. dual_tensor_map r
       (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
       (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h)
       (tensor_module_map r (tensor_module r (dual_module r (algebra_module
       (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B ring)
       h)),dual_module r (algebra_module (r:A ring,s:B ring) h)) (dual_module r
       (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
       (r:A ring,s:B ring) h)),dual_module r (algebra_module (r:A ring,s:B
       ring) h)) (dual_tensor_map r (algebra_module (r:A ring,s:B ring)
       h,algebra_module (r:A ring,s:B ring) h)) (\x:B->A. x) z) (module_tensor
       r (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
       (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h)
       (module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
       (r:A ring,s:B ring) h) x y) w)`] MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `tensor_module r (tensor_module
        r (dual_module r (algebra_module (r:A ring,s:B ring) h),dual_module r
        (algebra_module (r:A ring,s:B ring) h)),dual_module r (algebra_module
        (r:A ring,s:B ring) h))`; `dual_module r (tensor_module r
        (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
        (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h))`;
        `ring_module(r:A ring)`;
      `\z. dual_tensor_map r (tensor_module r (algebra_module (r:A ring,s:B
          ring) h,algebra_module (r:A ring,s:B ring) h),algebra_module (r:A
          ring,s:B ring) h) (tensor_module_map r (tensor_module r (dual_module
          r (algebra_module (r:A ring,s:B ring) h),dual_module r
          (algebra_module (r:A ring,s:B ring) h)),dual_module r (algebra_module
          (r:A ring,s:B ring) h)) (dual_module r (tensor_module r
          (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
          ring) h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
          (dual_tensor_map r (algebra_module (r:A ring,s:B ring)
          h,algebra_module (r:A ring,s:B ring) h)) (\x:B->A. x) z)`;
      `\F. F (module_tensor r (tensor_module r (algebra_module (r:A ring,s:B
          ring) h,algebra_module (r:A ring,s:B ring) h),algebra_module (r:A
          ring,s:B ring) h) (module_tensor r (algebra_module (r:A ring,s:B
          ring) h,algebra_module (r:A ring,s:B ring) h) x y) w):A`]
          MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `tensor_module r
         (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
         h),dual_module r (algebra_module (r:A ring,s:B ring) h)),dual_module r
         (algebra_module (r:A ring,s:B ring) h))`; `tensor_module r
         (dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring)
         h,algebra_module (r:A ring,s:B ring) h)),dual_module r (algebra_module
         (r:A ring,s:B ring) h))`; `dual_module r (tensor_module r
         (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
         (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h))`;
        `tensor_module_map r (tensor_module r (dual_module r (algebra_module
            (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B
            ring) h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
            (dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring)
            h,algebra_module (r:A ring,s:B ring) h)),dual_module r
            (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h)) (\x:B->A. x)`; `dual_tensor_map r (tensor_module r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h),algebra_module (r:A ring,s:B ring) h)`]
            MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
          ASM_SIMP_TAC[MODULE_TENSOR_MODULE]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z0:((B->A)#(B->A)->A)->bool`; `g:B->A`] THEN STRIP_TAC
      THEN
  SUBGOAL_THEN `(z0:((B->A)#(B->A)->A)->bool) IN
      group_carrier(FST(tensor_module r (dual_module r (algebra_module (r:A
      ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B ring)
      h))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
       `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`] TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `(z0:((B->A)#(B->A)->A)->bool) IN ring_carrier(tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))))` THEN
    SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `z0:((B->A)#(B->A)->A)->bool` o MATCH_MP
      MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th -> rand(concl th) =
      `dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; MODULE_TENSOR_BILINEAR_GEN;
      MODULE_ALGEBRA_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The Hopf algebra s* (Waterhouse 2.4). The comultiplication of s* is       *)
(* coassociative (CARTIER_DUAL_COASSOC): both sides lie in the triple tensor *)
(* ring, so by TENSOR3_DUAL_SEPARATION it is enough to compare their values  *)
(* at (x (x) y) (x) w, which the pairing principle (CARTIER_COMUL_PAIRING,   *)
(* once on the left and twice, nested, on the right) computes as ph((xy)w)   *)
(* and ph(x(yw)). Since s is commutative, s* is cocommutative                *)
(* (CARTIER_DUAL_COCOMMUTATIVE): the swap of D(ph) takes the value ph(yx) at *)
(* x (x) y, so it is D(ph) by the uniqueness in CARTIER_COMUL. With the      *)
(* algebra maps and the counit and antipode laws, s* is then a cocommutative *)
(* Hopf algebra over r, with counit ph |-> ph(1) and antipode ph |-> ph o i, *)
(* and it is finite free of the same rank as s (CARTIER_DUAL_HOPF_ALGEBRA,   *)
(* with DUAL_MODULE_FINITE_BASIS).                                           *)
(* ------------------------------------------------------------------------- *)

let CARTIER_DUAL_COASSOC = prove
 (`!r s (h:A->B) d e i b ph.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        ph IN ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))
        ==> hopf_conv (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring3
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),tensor_ring3_inj1 (r,cartier_ring (r:A ring,s:B
            ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
            (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier
            s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A ring,s:B
            ring) h) (hopf_conv (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),tensor_ring3 (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),tensor_ring3_inj1 (r,cartier_ring
            (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
            (cartier_comul (r:A ring,s:B ring) h) (tensor_ring3_inj1
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))))) (tensor_ring3_inj2 (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))))) (tensor_ring3_inj3 (r,cartier_ring
            (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ph =
            hopf_conv (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring3
                (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
                ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier
                s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring3_inj1
                (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
                ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier
                s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A
                ring,s:B ring) h) (tensor_ring3_inj1 (r,cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
                RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
                x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))))) (hopf_conv (r,cartier_ring (r:A ring,s:B
                ring) h (d,e),tensor_ring3 (r,cartier_ring (r:A ring,s:B ring)
                h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
                (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s)
                (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier
                s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
                (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
                RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
                x))),tensor_ring3_inj1 (r,cartier_ring (r:A ring,s:B ring) h
                (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
                (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s)
                (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier
                s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
                (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
                RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
                (cartier_comul (r:A ring,s:B ring) h) (tensor_ring3_inj2
                (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
                ring_mul r a ((e:B->A) x))))) (tensor_ring3_inj3
                (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
                ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
                (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
                ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
                r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
                ring_mul r a ((e:B->A) x)))))) ph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; tensor_ring3_inj2;
      tensor_ring3_inj3; GSYM o_ASSOC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
      `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
       TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] ALGEBRA_HOMOMORPHISM_CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ph IN group_carrier(FST(dual_module r (algebra_module (r:A
      ring,s:B ring) h)))` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) /\ ring_homomorphism(r,tensor_ring (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`
      STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) /\
    algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) (tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) /\
    algebra_homomorphism (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),tensor_ring
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) /\
    algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
        h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
        tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inr
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
       ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
       h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
       tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) (tensor_ring_inl (r,tensor_ring
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))) /\
    algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
        h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
        tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inr
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
       h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
       tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) (hopf_conv (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A
       ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inr
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))))) /\
    algebra_homomorphism (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
        h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
        tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (hopf_conv
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) (cartier_comul (r:A ring,s:B ring) h) (tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inr
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) (tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOPF_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_module r (dual_module r (algebra_module
      (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B ring)
      h))`; `algebra_module (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
      h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))`; `dual_module r (algebra_module (r:A ring,s:B ring) h)`;
      `algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
      TENSOR_MODULE_SOURCE_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`) (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`))) THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
       ring) h)))
        ==> cartier_comul (r:A ring,s:B ring) h p IN ring_carrier(tensor_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))))) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                   ==> dual_tensor_map r (algebra_module (r:A ring,s:B ring)
                       h,algebra_module (r:A ring,s:B ring) h) (cartier_comul
                       (r:A ring,s:B ring) h p) (module_tensor r
                       (algebra_module (r:A ring,s:B ring) h,algebra_module
                       (r:A ring,s:B ring) h) x y) = p(ring_mul s x y)) /\
            p IN EXTENSIONAL (ring_carrier s) /\
            (!x. x IN ring_carrier s ==> p x IN ring_carrier r) /\
            (!a x. a IN ring_carrier r /\ x IN ring_carrier s ==> p(ring_mul s
                (h a) x) = ring_mul r a (p x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `p:B->A`]
        CARTIER_COMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `cartier_ring
         (r:A ring,s:B ring) h (d,e)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [algebra_homomorphism] o
        check (fun th -> rand(concl th) = `cartier_comul (r:A ring,s:B ring)
            h`));
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
          `p:B->A`] IN_DUAL_MODULE) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ==> tensor_ring_lift
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
      (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
      x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) z = tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) z` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
        `cartier_ring (r:A ring,s:B ring) h (d,e)`; `tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))`; `tensor_ring (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))`; `(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))`; `(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))`; `tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))`; `tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `tensor_ring_inr
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))`; `tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))`] TENSOR_RING_LIFT_COMPOSE) THEN
    MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
        `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`;
        `z:((B->A)#(B->A)->A)->bool`] TENSOR_RING_LIFT_INJECTIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `z:((B->A)#(B->A)->A)->bool`) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MAP_EVERY (fun (f,g) -> MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A
      ring,s:B ring) h (d,e)`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; f; g]
      TENSOR_RING_LIFT) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`hopf_conv (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) (cartier_comul (r:A ring,s:B ring) h) (tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))`,`tensor_ring_inr
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))`,`hopf_conv (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
       h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
       tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A ring,s:B ring) h)
       (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
       ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
       tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))))) (tensor_ring_inr (r,tensor_ring
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))`; `tensor_ring_inl
       (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
       (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
       ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
       (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inr
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))`,`tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A
       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))))`] THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  SUBGOAL_THEN `cartier_comul (r:A ring,s:B ring) h ph IN
      ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
       ring) h))) ==> (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
       ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
       (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) a IN
       ring_carrier(tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
       (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
       ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x)))))) /\
    (!a. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
        ring) h))) ==> (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) a IN
        ring_carrier(tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))))) /\
    (!a. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
        ring) h))) ==> (tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) a IN ring_carrier(tensor_ring (r,tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) /\
    (!a. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
        ring) h))) ==> (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) a IN
        ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) /\
    (!a. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
        ring) h))) ==> (tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) a IN
        ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) /\
    (!a b. a IN group_carrier(FST(dual_module r (algebra_module (r:A ring,s:B
        ring) h))) /\ b IN group_carrier(FST(dual_module r (algebra_module (r:A
        ring,s:B ring) h))) ==> module_tensor r (dual_module r (algebra_module
        (r:A ring,s:B ring) h),dual_module r (algebra_module (r:A ring,s:B
        ring) h)) a b IN ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) /\
    (!a b. a IN ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) /\ b IN
        ring_carrier(tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ==> ring_mul
        (tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
        (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) a)
        (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) b) =
        tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
        (ring_mul (tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) a b)) /\
    tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring (r,cartier_ring
        (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
        ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (hopf_conv
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) (cartier_comul (r:A ring,s:B ring) h) (tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))),tensor_ring_inr
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (cartier_comul (r:A
        ring,s:B ring) h ph) IN ring_carrier(tensor_ring (r,tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) /\ tensor_ring_lift
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),hopf_conv (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
        h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
        ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
        tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A
        ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inr
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) (cartier_comul
        (r:A ring,s:B ring) h ph) IN ring_carrier(tensor_ring (r,tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
          ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
          ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
          ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
          ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r:A ring,s:B ring) h (d,e)` THEN
          ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
          `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
          TENSOR_RING_MODULE_TENSOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
          (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `tensor_ring
          (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
          (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
          ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
          ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
          ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
          x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
          x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
          x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
          x))))`; `tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B
          ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
          RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
          RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
          x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
          (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
          ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
          ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
          ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
          ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
          ring_mul r a ((e:B->A) x))))`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
          (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))` THEN
          ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
          (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))` THEN
          ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
      `b:B->bool`] TENSOR3_DUAL_SEPARATION) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,cartier_ring (r:A ring,s:B ring)
       h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `cartier_ring (r:A
       ring,s:B ring) h (d,e)`; `tensor_ring_inl (r,cartier_ring (r:A ring,s:B
       ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a.
       RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`]
       TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1
        th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `w:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`; `x:B`; `y:B`; `w:B`]
      CARTIER_TENSOR3_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`; `\z. dual_tensor_map r (tensor_module r
      (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h),algebra_module (r:A ring,s:B ring) h) (tensor_module_map r
      (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
      h),dual_module r (algebra_module (r:A ring,s:B ring) h)),dual_module r
      (algebra_module (r:A ring,s:B ring) h)) (dual_module r (tensor_module r
      (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
      (dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h)) (\x:B->A. x) (tensor_ring_lift (r,cartier_ring
      (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
      (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (hopf_conv
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),tensor_ring_inl (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
      (cartier_comul (r:A ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
      (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inr
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))),tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
      x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))) z)) (module_tensor r (tensor_module r (algebra_module
      (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h),algebra_module (r:A ring,s:B ring) h) (module_tensor r (algebra_module
      (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h) x y) w)`;
      `module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h) (ring_mul s x y) (w:B)`; `ph:B->A`]
      CARTIER_COMUL_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module (r,tensor_ring
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))))) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `algebra_module
         (r,tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
         (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `ring_module(r:A
         ring)`; `tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (hopf_conv
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
         (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A
         ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
         ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))),tensor_ring_inr
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))`; `\z.
         dual_tensor_map r (tensor_module r (algebra_module (r:A ring,s:B ring)
         h,algebra_module (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B
         ring) h) (tensor_module_map r (tensor_module r (dual_module r
         (algebra_module (r:A ring,s:B ring) h),dual_module r (algebra_module
         (r:A ring,s:B ring) h)),dual_module r (algebra_module (r:A ring,s:B
         ring) h)) (dual_module r (tensor_module r (algebra_module (r:A
         ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h)),dual_module r
         (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h)) (\x:B->A. x) z) (module_tensor r (tensor_module r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h),algebra_module (r:A ring,s:B ring) h) (module_tensor r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h) x y) w)`] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
          ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[HOPF_CONV_APPLY; TENSOR_RING_MUL_INL_INR;
          TENSOR_RING_LIFT_DUAL; RING_MUL]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`; `\z. dual_tensor_map r (tensor_module r
      (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h),algebra_module (r:A ring,s:B ring) h) (tensor_module_map r
      (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
      h),dual_module r (algebra_module (r:A ring,s:B ring) h)),dual_module r
      (algebra_module (r:A ring,s:B ring) h)) (dual_module r (tensor_module r
      (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
      (dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h)) (\x:B->A. x) (tensor_ring_lift (r,cartier_ring
      (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
      (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
      (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),hopf_conv (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
      (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
      (cartier_comul (r:A ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
      (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
      (tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
      ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))) z)) (module_tensor r
      (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h)
      (module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h) x y) w)`; `module_tensor r (algebra_module (r:A
      ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h) (x:B) (ring_mul s
      y w)`; `ph:B->A`] CARTIER_COMUL_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module (r,tensor_ring
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))))) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `algebra_module
         (r,tensor_ring (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
         (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `ring_module(r:A
         ring)`; `tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inl
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),hopf_conv
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring (r,tensor_ring
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
         (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
         tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (cartier_comul (r:A
         ring,s:B ring) h) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
         ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
         x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inr
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
         ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B
         ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
         RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))))`;
         `\z. dual_tensor_map r (tensor_module r (algebra_module (r:A ring,s:B
         ring) h,algebra_module (r:A ring,s:B ring) h),algebra_module (r:A
         ring,s:B ring) h) (tensor_module_map r (tensor_module r (dual_module r
         (algebra_module (r:A ring,s:B ring) h),dual_module r (algebra_module
         (r:A ring,s:B ring) h)),dual_module r (algebra_module (r:A ring,s:B
         ring) h)) (dual_module r (tensor_module r (algebra_module (r:A
         ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h)),dual_module r
         (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h)) (\x:B->A. x) z) (module_tensor r (tensor_module r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h),algebra_module (r:A ring,s:B ring) h) (module_tensor r
         (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
         ring) h) x y) w)`] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
          ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:B->A`; `q:B->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
    SUBGOAL_THEN `(h:A->B)((p:B->A) x) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`; `b:B->bool`; `\z. dual_tensor_map r (tensor_module
        r (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
        ring) h),algebra_module (r:A ring,s:B ring) h) (tensor_module_map r
        (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
        h),dual_module r (algebra_module (r:A ring,s:B ring) h)),dual_module r
        (algebra_module (r:A ring,s:B ring) h)) (dual_module r (tensor_module r
        (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
        ring) h)),dual_module r (algebra_module (r:A ring,s:B ring) h))
        (dual_tensor_map r (algebra_module (r:A ring,s:B ring) h,algebra_module
        (r:A ring,s:B ring) h)) (\x:B->A. x) (ring_mul (tensor_ring
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))) p) (tensor_ring_lift (r,cartier_ring (r:A ring,s:B
        ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
        ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),tensor_ring_inr
        (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
        (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
        ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
        (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
        (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
        (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) z))) (module_tensor
        r (tensor_module r (algebra_module (r:A ring,s:B ring) h,algebra_module
        (r:A ring,s:B ring) h),algebra_module (r:A ring,s:B ring) h)
        (module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
        (r:A ring,s:B ring) h) x y) w)`; `module_tensor r (algebra_module (r:A
        ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h) (ring_mul s
        ((h:A->B) ((p:B->A) x)) y) (w:B)`; `q:B->A`] CARTIER_COMUL_PAIRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_MUL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module
           (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
           (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
           ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s)
           (\x. ring_mul r a ((e:B->A) x))))`; `algebra_module (r,tensor_ring
           (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
           ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
           ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring (r,cartier_ring
           (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
           (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
           (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
           tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
           `ring_module(r:A ring)`; `\z. ring_mul (tensor_ring (r,tensor_ring
           (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
           ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h
           (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
           ((tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
           h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
           ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
           ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring (r:A ring,s:B
           ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) p)
           (tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
           (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
           ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
           ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
           a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A
           ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
           (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
           ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
           ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s)
           (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
           (\x. ring_mul r a ((e:B->A) x)))) o tensor_ring_inl (r,cartier_ring
           (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
           (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
           a ((e:B->A) x)))) (tensor_ring_inl (r,tensor_ring (r,cartier_ring
           (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
           (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
           (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
           tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),tensor_ring_inr
           (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
           (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring (r:A
           ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
           ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
           ((e:B->A) x))))) z)`; `\z. dual_tensor_map r (tensor_module r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
           ring) h),algebra_module (r:A ring,s:B ring) h) (tensor_module_map r
           (tensor_module r (dual_module r (algebra_module (r:A ring,s:B ring)
           h),dual_module r (algebra_module (r:A ring,s:B ring) h)),dual_module
           r (algebra_module (r:A ring,s:B ring) h)) (dual_module r
           (tensor_module r (algebra_module (r:A ring,s:B ring)
           h,algebra_module (r:A ring,s:B ring) h)),dual_module r
           (algebra_module (r:A ring,s:B ring) h)) (dual_tensor_map r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
           ring) h)) (\x:B->A. x) z) (module_tensor r (tensor_module r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
           ring) h),algebra_module (r:A ring,s:B ring) h) (module_tensor r
           (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
           ring) h) x y) w)`] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module
            (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
            (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
            `algebra_module (r,tensor_ring (r,tensor_ring (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h
            (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
            tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
            `algebra_module (r,tensor_ring (r,tensor_ring (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl (r,tensor_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h
            (d,e)) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
            tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
            `tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
            (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring
            (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
            a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
            a ((e:B->A) x))),tensor_ring_inl (r,tensor_ring (r,cartier_ring
            (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
            (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
            (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
            tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
            (tensor_ring_inl (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring)
            h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring
            (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x)))) o tensor_ring_inr (r,cartier_ring (r:A ring,s:B
            ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))),tensor_ring_inr (r,tensor_ring (r,cartier_ring (r:A ring,s:B
            ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))),cartier_ring (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s)
            (\x. ring_mul r a ((e:B->A) x)))))`; `\z. ring_mul (tensor_ring
            (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),cartier_ring
            (r:A ring,s:B ring) h (d,e)) (tensor_ring_inl (r,cartier_ring (r:A
            ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
            ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))))) ((tensor_ring_inl (r,tensor_ring (r,cartier_ring
            (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
            (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x)))),cartier_ring (r:A ring,s:B ring) h (d,e))
            (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o
            tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) p) z`]
            MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
             ASM_REWRITE_TAC[];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MUL THEN ASM_SIMP_TAC[]];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
        ASM_SIMP_TAC[o_THM; TENSOR_RING_MUL_INL_INR] THEN
        ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
            TENSOR_RING_LIFT_DUAL; RING_MUL] THEN
        ASM_SIMP_TAC[RING_MUL_AC]];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    ASM_SIMP_TAC[TENSOR_RING_LIFT; ALGEBRA_HOMOMORPHISM_ID;
        TENSOR_RING_LIFT_DUAL; RING_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  ASM_SIMP_TAC[TENSOR_RING_LIFT; ALGEBRA_HOMOMORPHISM_ID; RING_MUL;
      RING_MUL_ASSOC]);;

let CARTIER_DUAL_COCOMMUTATIVE = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> hopf_cocommutative
             (r,cartier_ring (r,s) h (d,e))
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
             (cartier_comul (r,s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
      `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
       TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] ALGEBRA_HOMOMORPHISM_CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`) (ASSUME `module r
      (algebra_module (r:A ring,s:B ring) h)`))) THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`; `tensor_ring (r,cartier_ring
      (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e))
      ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`;
      `tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x)))`; `tensor_ring_inr (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
      `tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring
      (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
      ring_mul r a ((e:B->A) x))))`] TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
       ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  REWRITE_TAC[hopf_cocommutative] THEN X_GEN_TAC `ph:B->A` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`; `ph:B->A`]
      CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
       `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
       (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`] TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `tensor_ring
        (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
        ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [algebra_homomorphism] o
        check (fun th -> rand(concl th) = `tensor_ring_lift (r,cartier_ring
            (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h
            (d,e),tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
            x))),tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
            (tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),tensor_ring_inl
            (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A
            ring,s:B ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))))`));
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `cartier_ring
          (r:A ring,s:B ring) h (d,e)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [algebra_homomorphism] o
        check (fun th -> rand(concl th) = `cartier_comul (r:A ring,s:B ring)
            h`))];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module_tensor r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h) (x:B) (y:B) IN
      group_carrier(FST(tensor_module r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
       `algebra_module (r:A ring,s:B ring) h`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`; `\z. dual_tensor_map r (algebra_module
      (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h)
      (tensor_ring_lift (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),tensor_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) (tensor_ring_inr
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))),tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
      (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) z) (module_tensor r
      (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B ring)
      h) (x:B) (y:B))`; `module_tensor r (algebra_module (r:A ring,s:B ring)
      h,algebra_module (r:A ring,s:B ring) h) (y:B) (x:B)`; `ph:B->A`]
      CARTIER_COMUL_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module (r,tensor_ring
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))))) (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring)
         h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`; `algebra_module
         (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))))`; `ring_module(r:A ring)`; `tensor_ring_lift
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e),tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))) (tensor_ring_inr (r,cartier_ring (r:A ring,s:B ring) h
         (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
         (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))),tensor_ring_inl
         (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
         ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
         ((e:B->A) x)))))`; `\z. dual_tensor_map r (algebra_module (r:A
         ring,s:B ring) h,algebra_module (r:A ring,s:B ring) h) z
         (module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
         (r:A ring,s:B ring) h) (x:B) (y:B))`]
         MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
           ASM_REWRITE_TAC[];
        MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module
            (r,tensor_ring (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))))
            (tensor_ring_inl (r,cartier_ring (r:A ring,s:B ring) h
            (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) o (\a.
            RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`;
            `dual_module r (tensor_module r (algebra_module (r:A ring,s:B ring)
            h,algebra_module (r:A ring,s:B ring) h))`; `ring_module(r:A ring)`;
            `dual_tensor_map r (algebra_module (r:A ring,s:B ring)
            h,algebra_module (r:A ring,s:B ring) h)`; `\F. F (module_tensor r
            (algebra_module (r:A ring,s:B ring) h,algebra_module (r:A ring,s:B
            ring) h) (x:B) (y:B)):A`] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM THEN
             ASM_REWRITE_TAC[];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
              ASM_REWRITE_TAC[MODULE_TENSOR_MODULE]]];
      MAP_EVERY X_GEN_TAC [`p:B->A`; `q:B->A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_MUL_INR_INL] THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; TENSOR_RING_LIFT_DUAL]
          THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
          `p:B->A`] IN_DUAL_MODULE) THEN
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
          `q:B->A`] IN_DUAL_MODULE) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
      `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

let CARTIER_DUAL_HOPF_ALGEBRA = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> hopf_algebra (r,cartier_ring (r,s) h (d,e))
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
             (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
              dual_module_map (algebra_module (r,s) h) i) /\
            hopf_cocommutative (r,cartier_ring (r,s) h (d,e))
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
             (cartier_comul (r,s) h) /\
            ?c. FINITE c /\ CARD c = CARD b /\
                module_basis r
                 (algebra_module (r,cartier_ring (r,s) h (d,e))
                   (\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul r a (e x))))
                 c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hopf_algebra] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_CARTIER_RING THEN
      EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_CARTIER_COMUL THEN
      MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_CARTIER_COUNIT THEN
      EXISTS_TAC `i:B->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_CARTIER_ANTIPODE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `ph:B->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
          `e:B->A`; `i:B->B`; `b:B->bool`; `ph:B->A`]
          CARTIER_DUAL_COUNIT_ANTIPODE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `ph:B->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC CARTIER_DUAL_COASSOC THEN
      MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CARTIER_DUAL_COCOMMUTATIVE THEN
    MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] CARTIER_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
        `b:B->bool`] DUAL_MODULE_FINITE_BASIS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(B->A)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBST1_TAC(SYM(ISPEC `c:(B->A)->bool` IMAGE_ID)) THEN
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
    EXISTS_TAC `dual_module r (algebra_module (r:A ring,s:B ring) h)` THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE] THEN
    ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_ID; GROUP_HOMOMORPHISM_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The double dual (Waterhouse 2.4). Write s** for the Cartier dual of the   *)
(* Hopf algebra s*: the ring cartier_ring (r,c) u (D,E), where c is          *)
(* cartier_ring (r,s) h (d,e) with structure map u, D =                      *)
(* cartier_comul (r,s) h and E is the counit ph |-> ph(1). The evaluation    *)
(* map ev = dual_module_eval r (algebra_module (r,s) h), which sends x to    *)
(* ph |-> ph(x), is an isomorphism of r-algebras from s onto s**             *)
(* (CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM): it is additive and bijective        *)
(* because s is finite free (MODULE_ISOMORPHISM_DUAL_MODULE_EVAL), and       *)
(* multiplicative by the pairing principle, since the convolution of ev(x)   *)
(* and ev(y) takes the value ph(xy) at ph (CARTIER_BIDUAL_EVAL_MUL). It      *)
(* carries d to the comultiplication of s**: both D(ev(x)) and the image of  *)
(* d(x) under the tensor square of ev pair with p (x) q to [p,q](d(x)) =     *)
(* (p * q)(x), the second by checking pure tensors of s (x) s                *)
(* (CARTIER_BIDUAL_EVAL_COMUL). It also matches the counits and the          *)
(* antipodes, so s = s** as Hopf algebras (CARTIER_BIDUAL).                  *)
(* ------------------------------------------------------------------------- *)

let CARTIER_BIDUAL_EVAL_MUL = prove
 (`!r s (h:A->B) d e i b x y.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        x IN ring_carrier s /\ y IN ring_carrier s
        ==> hopf_conv (r,cartier_ring (r,s) h (d,e),r)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
              (\x. x))
             (cartier_comul (r,s) h)
             (dual_module_eval r (algebra_module (r,s) h) x)
             (dual_module_eval r (algebra_module (r,s) h) y) =
            dual_module_eval r (algebra_module (r,s) h) (ring_mul s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
      `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`] th))
   [RING_HOMOMORPHISM_CARTIER_RING; TENSOR_MODULE_CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(r,tensor_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e)) ((\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))) (tensor_ring_inl
      (r,cartier_ring (r:A ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B
      ring) h (d,e)) ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))),(\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x)))) o (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ring_carrier s ==> dual_module_eval r (algebra_module
      (r:A ring,s:B ring) h) z IN group_carrier(FST(dual_module r
      (algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
       `e:B->A`; `i:B->B`] DUAL_CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
        DUAL_MODULE_EVAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`;
      `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `(\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`; `dual_module_eval r
      (algebra_module (r:A ring,s:B ring) h) (x:B)`; `dual_module_eval r
      (algebra_module (r:A ring,s:B ring) h) (y:B)`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(cartier_ring (r:A
      ring,s:B ring) h (d,e))` THEN
  REWRITE_TAC[HOPF_CONV_EXTENSIONAL] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[dual_module_eval; RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  X_GEN_TAC `ph:B->A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HOPF_CONV_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`; `tensor_ring_lift (r,cartier_ring (r:A
      ring,s:B ring) h (d,e),cartier_ring (r:A ring,s:B ring) h (d,e),r) ((\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),(\x:A. x))
      (dual_module_eval r (algebra_module (r:A ring,s:B ring) h)
      (x:B),dual_module_eval r (algebra_module (r:A ring,s:B ring) h) (y:B))`;
      `module_tensor r (algebra_module (r:A ring,s:B ring) h,algebra_module
      (r:A ring,s:B ring) h) (x:B) (y:B)`; `ph:B->A`] CARTIER_COMUL_PAIRING)
      THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
         ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING_LIFT_DUAL] THEN
      ASM_SIMP_TAC[dual_module_eval; RESTRICTION]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
      `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[dual_module_eval; RESTRICTION]);;

let CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> algebra_isomorphism
             (r,s,cartier_ring (r,cartier_ring (r,s) h (d,e))
                    (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
                    (cartier_comul (r,s) h,(\ph. ph (ring_1 s))))
             (h,(\a. RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                       (\ph. ring_mul r a (ph (ring_1 s)))))
             (dual_module_eval r (algebra_module (r,s) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:(B->A)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] DUAL_CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`;
      `cartier_comul (r:A ring,s:B ring) h`; `(\ph:B->A. ph (ring_1 s))`;
      `dual_module_map (algebra_module (r:A ring,s:B ring) h) (i:B->B)`]
      CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
      `b:B->bool`] MODULE_ISOMORPHISM_DUAL_MODULE_EVAL) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
      GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s,cartier_ring (r,cartier_ring (r:A ring,s:B
      ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
      ((e:B->A) x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1
      s)))) (dual_module_eval r (algebra_module (r:A ring,s:B ring) h))`
      ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[dual_module_eval];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARTIER_BIDUAL_EVAL_MUL THEN
      MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[algebra_isomorphism; RING_ISOMORPHISM] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[dual_module_eval; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`; `f:B->A`]
      IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `ring_1 s:B`] o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_1]);;

let CARTIER_BIDUAL_EVAL_COMUL = prove
 (`!r s (h:A->B) d e i b x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        x IN ring_carrier s
        ==> cartier_comul
             (r,cartier_ring (r,s) h (d,e))
             (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
             (dual_module_eval r (algebra_module (r,s) h) x) =
            tensor_ring_map
             (r,s,s,cartier_ring (r,cartier_ring (r,s) h (d,e))
                      (\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x)))
                      (cartier_comul (r,s) h,(\ph. ph (ring_1 s))),
              cartier_ring (r,cartier_ring (r,s) h (d,e))
               (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
               (cartier_comul (r,s) h,(\ph. ph (ring_1 s))))
             (h,h,
              (\a. RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                     (\ph. ring_mul r a (ph (ring_1 s)))),
              (\a. RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                     (\ph. ring_mul r a (ph (ring_1 s)))))
             (dual_module_eval r (algebra_module (r,s) h),
              dual_module_eval r (algebra_module (r,s) h))
             (d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) h)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:(B->A)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r,cartier_ring (r:A ring,s:B ring) h
      (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
      x))))` ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC]
      THEN
  MAP_EVERY (fun th -> MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `cartier_ring (r:A
      ring,s:B ring) h (d,e)`; `(\a. RESTRICTION (ring_carrier s) (\x. ring_mul
      r a ((e:B->A) x)))`; `cartier_comul (r:A ring,s:B ring) h`; `(\ph:B->A.
      ph (ring_1 s))`; `dual_module_map (algebra_module (r:A ring,s:B ring) h)
      (i:B->B)`] th)))
   [RING_HOMOMORPHISM_CARTIER_RING; CARTIER_RING_ALGEBRA_MODULE;
       TENSOR_MODULE_CARTIER_RING; CARTIER_RING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(MATCH_MP DUAL_TENSOR_MAP (CONJ (ASSUME `module r
      (algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`) (ASSUME
      `module r (algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e))
      (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))`)))
      THEN
  SUBGOAL_THEN `!z. z IN ring_carrier s ==> dual_module_eval r (algebra_module
      (r:A ring,s:B ring) h) z IN group_carrier(FST(dual_module r
      (algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))))`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) =
        `ring_carrier(cartier_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e))
        (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))
        (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))))`)) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [algebra_homomorphism] o
      check (fun th -> rand(concl th) = `dual_module_eval r (algebra_module
          (r:A ring,s:B ring) h)`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `cartier_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul (r:A
      ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))`; `cartier_ring
      (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
      (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul (r:A
      ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))`; `h:A->B`; `h:A->B`; `(\a.
      RESTRICTION (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e)))
      (\ph:B->A. ring_mul r a (ph (ring_1 s))))`; `(\a. RESTRICTION
      (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
      ring_mul r a (ph (ring_1 s))))`; `dual_module_eval r (algebra_module (r:A
      ring,s:B ring) h)`; `dual_module_eval r (algebra_module (r:A ring,s:B
      ring) h)`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r:A
      ring,s:B ring,s) (h:A->B,h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [algebra_homomorphism] o
      check (fun th -> rand(concl th) = `d:B->(B#B->A)->bool`));
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r:A ring,s:B ring) h (d,e)`; `(\a.
      RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))`;
      `c:(B->A)->bool`; `dual_module_eval r (algebra_module (r:A ring,s:B ring)
      h) (x:B)`] CARTIER_COMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS)]
      THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,cartier_ring (r:A ring,s:B
       ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
       ((e:B->A) x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph
       (ring_1 s)))`; `cartier_ring (r,cartier_ring (r:A ring,s:B ring) h
       (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
       x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))`;
       `(\a. RESTRICTION (ring_carrier(cartier_ring (r:A ring,s:B ring) h
       (d,e))) (\ph:B->A. ring_mul r a (ph (ring_1 s))))`; `(\a. RESTRICTION
       (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
       ring_mul r a (ph (ring_1 s))))`] TENSOR_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `tensor_ring (r:A
        ring,s:B ring,s) (h:A->B,h)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [algebra_homomorphism] o
      check (fun th -> rand(concl th) = `tensor_ring_map (r,s,s,cartier_ring
          (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul (r:A
          ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))),cartier_ring
          (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
          (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul (r:A
          ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))) (h,h,(\a. RESTRICTION
          (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
          ring_mul r a (ph (ring_1 s)))),(\a. RESTRICTION
          (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
          ring_mul r a (ph (ring_1 s))))) (dual_module_eval r (algebra_module
          (r:A ring,s:B ring) h),dual_module_eval r (algebra_module (r:A
          ring,s:B ring) h))`));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:B->A`; `q:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p IN group_carrier(FST(dual_module r (algebra_module (r:A
      ring,s:B ring) h))) /\ q IN group_carrier(FST(dual_module r
      (algebra_module (r:A ring,s:B ring) h))) /\
                ring_mul (cartier_ring (r:A ring,s:B ring) h (d,e)) p q IN
                    group_carrier(FST(dual_module r (algebra_module (r:A
                    ring,s:B ring) h)))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
       `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `dual_module_eval r (algebra_module (r:A ring,s:B ring) h) x
      (ring_mul (cartier_ring (r:A ring,s:B ring) h (d,e)) p q) =
      tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x:A. x)) (p,q)
      ((d:B->(B#B->A)->bool) x)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[dual_module_eval; RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
    ASM_SIMP_TAC[HOPF_CONV_APPLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
      `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
      `ring_module(r:A ring)`;
    `\t. dual_tensor_map r (algebra_module (r,cartier_ring (r:A ring,s:B ring)
        h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x))),algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
        RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))))
        (tensor_ring_map (r,s,s,cartier_ring (r,cartier_ring (r:A ring,s:B
        ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
        ((e:B->A) x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph
        (ring_1 s))),cartier_ring (r,cartier_ring (r:A ring,s:B ring) h (d,e))
        (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))
        (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))))
        (h,h,(\a. RESTRICTION (ring_carrier(cartier_ring (r:A ring,s:B ring) h
        (d,e))) (\ph:B->A. ring_mul r a (ph (ring_1 s)))),(\a. RESTRICTION
        (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
        ring_mul r a (ph (ring_1 s))))) (dual_module_eval r (algebra_module
        (r:A ring,s:B ring) h),dual_module_eval r (algebra_module (r:A ring,s:B
        ring) h)) t) (module_tensor r (algebra_module (r,cartier_ring (r:A
        ring,s:B ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul
        r a ((e:B->A) x))),algebra_module (r,cartier_ring (r:A ring,s:B ring) h
        (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
        x)))) p q)`; `tensor_ring_lift (r:A ring,s:B ring,s,r) (h:A->B,h,(\x:A.
        x)) (p:B->A,q)`] TENSOR_RING_LINEAR_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module (r,tensor_ring
         (r:A ring,s:B ring,s) (h:A->B,h)) (tensor_ring_inl (r,s,s) (h,h) o
         h)`; `dual_module r (tensor_module r (algebra_module (r,cartier_ring
         (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x.
         ring_mul r a ((e:B->A) x))),algebra_module (r,cartier_ring (r:A
         ring,s:B ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x.
         ring_mul r a ((e:B->A) x)))))`; `ring_module(r:A ring)`;
        `\t. dual_tensor_map r (algebra_module (r,cartier_ring (r:A ring,s:B
            ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x))),algebra_module (r,cartier_ring (r:A ring,s:B ring) h
            (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
            ((e:B->A) x)))) (tensor_ring_map (r,s,s,cartier_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
            (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))),cartier_ring
            (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
            (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))) (h,h,(\a.
            RESTRICTION (ring_carrier(cartier_ring (r:A ring,s:B ring) h
            (d,e))) (\ph:B->A. ring_mul r a (ph (ring_1 s)))),(\a. RESTRICTION
            (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
            ring_mul r a (ph (ring_1 s))))) (dual_module_eval r (algebra_module
            (r:A ring,s:B ring) h),dual_module_eval r (algebra_module (r:A
            ring,s:B ring) h)) t)`; `\F. F (module_tensor r (algebra_module
            (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))),algebra_module
            (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
            (ring_carrier s) (\x. ring_mul r a ((e:B->A) x)))) p q):A`]
            MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `algebra_module
           (r,tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)) (tensor_ring_inl
           (r,s,s) (h,h) o h)`; `algebra_module (r,tensor_ring (r,cartier_ring
           (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
           (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))),cartier_ring
           (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
           (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))) ((\a. RESTRICTION
           (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
           ring_mul r a (ph (ring_1 s)))),(\a. RESTRICTION
           (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
           ring_mul r a (ph (ring_1 s)))))) (tensor_ring_inl (r,cartier_ring
           (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
           (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s))),cartier_ring
           (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a. RESTRICTION
           (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))) (cartier_comul
           (r:A ring,s:B ring) h,(\ph:B->A. ph (ring_1 s)))) ((\a. RESTRICTION
           (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
           ring_mul r a (ph (ring_1 s)))),(\a. RESTRICTION
           (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
           ring_mul r a (ph (ring_1 s))))) o (\a. RESTRICTION
           (ring_carrier(cartier_ring (r:A ring,s:B ring) h (d,e))) (\ph:B->A.
           ring_mul r a (ph (ring_1 s)))))`; `dual_module r (tensor_module r
           (algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e)) (\a.
           RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x))),algebra_module (r,cartier_ring (r:A ring,s:B ring) h (d,e))
           (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A)
           x)))))`;
          `tensor_ring_map (r,s,s,cartier_ring (r,cartier_ring (r:A ring,s:B
              ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
              a ((e:B->A) x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A.
              ph (ring_1 s))),cartier_ring (r,cartier_ring (r:A ring,s:B ring)
              h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a
              ((e:B->A) x))) (cartier_comul (r:A ring,s:B ring) h,(\ph:B->A. ph
              (ring_1 s)))) (h,h,(\a. RESTRICTION (ring_carrier(cartier_ring
              (r:A ring,s:B ring) h (d,e))) (\ph:B->A. ring_mul r a (ph (ring_1
              s)))),(\a. RESTRICTION (ring_carrier(cartier_ring (r:A ring,s:B
              ring) h (d,e))) (\ph:B->A. ring_mul r a (ph (ring_1 s)))))
              (dual_module_eval r (algebra_module (r:A ring,s:B ring)
              h),dual_module_eval r (algebra_module (r:A ring,s:B ring) h))`;
              `dual_tensor_map r (algebra_module (r,cartier_ring (r:A ring,s:B
              ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
              a ((e:B->A) x))),algebra_module (r,cartier_ring (r:A ring,s:B
              ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r
              a ((e:B->A) x))))`] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
          ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
          MATCH_MP_TAC DUAL_TENSOR_MAP_TENSOR_RING_HOMOMORPHISM THEN
              ASM_SIMP_TAC[]];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
        REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
        MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,cartier_ring (r:A
            ring,s:B ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))`; `algebra_module (r,cartier_ring (r:A
            ring,s:B ring) h (d,e)) (\a. RESTRICTION (ring_carrier s) (\x.
            ring_mul r a ((e:B->A) x)))`] MODULE_TENSOR_BILINEAR_GEN) THEN
        ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]];
      MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
          RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MAP_EVERY X_GEN_TAC [`y:B`; `w:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[dual_module_eval; RESTRICTION]];
    DISCH_THEN(MP_TAC o SPEC `(d:B->(B#B->A)->bool) x`) THEN
    ASM_REWRITE_TAC[]]);;

let CARTIER_BIDUAL = prove
 (`!r s (h:A->B) d e i b.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b
        ==> algebra_isomorphism
             (r,s,cartier_ring (r,cartier_ring (r,s) h (d,e))
                    (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
                    (cartier_comul (r,s) h,(\ph. ph (ring_1 s))))
             (h,(\a. RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                       (\ph. ring_mul r a (ph (ring_1 s)))))
             (dual_module_eval r (algebra_module (r,s) h)) /\
            hopf_homomorphism
             (r,s,cartier_ring (r,cartier_ring (r,s) h (d,e))
                    (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x)))
                    (cartier_comul (r,s) h,(\ph. ph (ring_1 s))))
             (h,(\a. RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                       (\ph. ring_mul r a (ph (ring_1 s)))))
             (d,cartier_comul
                 (r,cartier_ring (r,s) h (d,e))
                 (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))
             (dual_module_eval r (algebra_module (r,s) h)) /\
            (!x. x IN ring_carrier s
                 ==> dual_module_eval r (algebra_module (r,s) h) x
                       (ring_1(cartier_ring (r,s) h (d,e))) = e x) /\
            (!x. x IN ring_carrier s
                 ==> dual_module_map
                      (algebra_module (r,cartier_ring (r,s) h (d,e))
                        (\a. RESTRICTION (ring_carrier s)
                               (\x. ring_mul r a (e x))))
                      (dual_module_map (algebra_module (r,s) h) i)
                      (dual_module_eval r (algebra_module (r,s) h) x) =
                     dual_module_eval r (algebra_module (r,s) h) (i x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
      `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASM_REWRITE_TAC[hopf_homomorphism] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC CARTIER_BIDUAL_EVAL_COMUL
       THEN
    MAP_EVERY EXISTS_TAC [`i:B->B`; `b:B->bool`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] CARTIER_RING) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] HOPF_COUNIT_DUAL) THEN
    ASM_SIMP_TAC[dual_module_eval; RESTRICTION];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
        `e:B->A`; `i:B->B`] CARTIER_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[dual_module_eval; dual_module_map; RESTRICTION_EXTENSION]
        THEN
    X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
        `i:B->B`]
      DUAL_MODULE_MAP_ALGEBRA_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B->A` o MATCH_MP
        MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[dual_module_map] THEN
    ASM_SIMP_TAC[RESTRICTION; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]]);;
