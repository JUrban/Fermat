(* ========================================================================= *)
(* The statements of two R = T theorems on universal deformation rings, as   *)
(* terms: from the data at the minimal level and the Hecke data of a chain   *)
(* of inserted primes to a point of the top Hecke ring for every lift of     *)
(* the top type.                                                             *)
(*                                                                           *)
(*   ml_rt_top_flat_text   flat at p                                         *)
(*   ml_rt_top_ord_text    ordinary at p: the flat chain, then the rung at   *)
(*                         p at its top                                      *)
(*                                                                           *)
(* Each is a closed term  !variables. A1 /\ .. /\ An ==> C.  The antecedents *)
(* hold the residual data at the minimal set of primes, the conditions at    *)
(* p, the character delta', the chain of inserted primes and the Hecke       *)
(* data: the minimal level with its Taylor-Wiles antecedent (the long one,   *)
(* on universal deformation rings given as pro-couples) and the rungs; in    *)
(* the second term also the ordinary level and the rung at p. C: every lift  *)
(* rw of r to l of the top type has an l-algebra map x from the top Hecke    *)
(* ring to l with tr (x (rT 0 f)) = tr (rw f) for every f. The two terms are *)
(* the conclusions of the theorems ML_RT_TOP_FLAT and ML_RT_TOP_ORD, with    *)
(* the names and the types of their variables.                               *)
(*                                                                           *)
(* The file holds terms only: no theorem and no definition. An antecedent    *)
(* that both terms have is written once, in the list ml_rt_chain_texts_ants. *)
(* Every quotation is closed: an antecedent stands under an abstraction of   *)
(* its free variables, which gives them their types, and every binder inside *)
(* carries its type. The file needs the files that define the constants of   *)
(* its terms, and nothing else.                                              *)
(* ========================================================================= *)

let ml_rt_chain_texts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
type_invention_error := false;;
needs "FLT/twpresentationflat.ml";;
type_invention_error := false;;
needs "FLT/flatcond.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "FLT/infgalois.ml";;
type_invention_error := false;;
needs "FLT/unipotent.ml";;
type_invention_error := false;;
needs "FLT/framedlocal.ml";;
type_invention_error := false;;
needs "FLT/deformationdet.ml";;
type_invention_error := false;;
needs "FLT/universalrep.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "FLT/schlessinger.ml";;
type_invention_error := false;;
needs "FLT/defcondbase.ml";;
type_invention_error := false;;
needs "FLT/contcohomology.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "FLT/deformation.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := ml_rt_chain_texts_saved_tie;;

let ml_rt_chain_texts_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The antecedents, each once and with its number: \ its free variables      *)
(* with their types. the antecedent.                                         *)
(* ------------------------------------------------------------------------- *)

let ml_rt_chain_texts_ants = map (snd o strip_abs)
 [(* 1 *)
  `\(qb:A ring). ring_char qb = 0`;
  (* 2 *)
  `\(qb:A ring). algebraically_closed_field qb`;
  (* 3 *)
  `\(qb:A ring). galois_extension (subfield_generated qb {},qb) I`;
  (* 4 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group).
     G' =
     galois_group
     (subfield_generated qb {},
      subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I Sp))
     I`;
  (* 5 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (top':(A->A)topology).
     top' =
     krull_topology
     (subfield_generated qb {},
      subfield_generated qb
      (maximal_unramified_outside (subfield_generated qb {},qb) I Sp))
     I`;
  (* 6 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (res:(A->A)->A->A).
     res =
     (\(f:A->A) (x:A).
          if x IN
             maximal_unramified_outside (subfield_generated qb {},qb) I Sp
          then f x
          else x)`;
  (* 7 *)
  `\(k:K ring). field k`;
  (* 8 *)
  `\(k:K ring). FINITE (ring_carrier k)`;
  (* 9 *)
  `\(k:K ring) (p:num). ring_char k = p`;
  (* 10 *)
  `\(p:num). prime p`;
  (* 11 *)
  `\(p:num). ~(p = 2)`;
  (* 12 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     group_homomorphism
     (galois_group (subfield_generated qb {},qb) I,general_linear_group k)
     r`;
  (* 13 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     galois_rep_odd (subfield_generated qb {},qb) I k r`;
  (* 14 *)
  `\(r:(A->A)->K^2^2) (res:(A->A)->A->A). !(g:A->A). r g = r (res g)`;
  (* 15 *)
  `\(Sp:(A->bool)->bool). FINITE Sp`;
  (* 16 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (p:num).
     ideal_generated (ring_of_integers (subfield_generated qb {}))
     {ring_of_num qb p} IN
     Sp`;
  (* 17 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     residual_galois_rep (subfield_generated qb {},qb) I k r`;
  (* 18 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r`;
  (* 19 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     !(g:A->A).
         g IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> (?(x:K) (y:K).
                  x IN ring_carrier k /\
                  y IN ring_carrier k /\
                  ring_matrix_trace k (r g) = ring_add k x y /\
                  ring_matrix_det k (r g) = ring_mul k x y)`;
  (* 20 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2).
     !(u:(A->A)->bool).
         u subgroup_of galois_group (subfield_generated qb {},qb) I /\
         {left_coset (galois_group
             (subfield_generated qb {},qb) I) g u | g | 
         g IN
         group_carrier (galois_group
             (subfield_generated qb {},qb) I)} HAS_SIZE
         2
         ==> absolutely_irreducible_group_module k
             (subgroup_generated
              (galois_group (subfield_generated qb {},qb) I)
             u)
             (free_module k {i | i < dimindex (:2)})
             (matrix_action k r)`;
  (* 21 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (p:num).
     p = 3
     ==> ~(9 divides
           CARD
           (IMAGE (matrix_action k r)
           (group_carrier (galois_group (subfield_generated qb {},qb) I))))`;
  (* 22 *)
  `\(Smin:num->bool). FINITE Smin`;
  (* 23 *)
  `\(Smin:num->bool) (p:num). p IN Smin`;
  (* 24 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (Smin:num->bool).
     !(q:num).
         q IN Smin
         ==> prime q /\
             ideal_generated (ring_of_integers (subfield_generated qb {}))
             {ring_of_num qb q} IN
             Sp`;
  (* 25 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
    (Vq:num->A->bool) (M:num->A->bool).
     !(q:num).
         q IN Smin /\ ~(q = p)
         ==> ~galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group k)
              r
              q /\
             (!(g:A->A).
                  g IN
                  group_carrier
                  (inertia_group (subfield_generated qb {},qb) I
                   (subring_generated qb (Vq q))
                  (M q))
                  ==> module_charpoly k (free_module k {i | i < 2})
                      (matrix_action k r g) =
                      poly_pow k
                      (poly_sub k (poly_var k one)
                      (poly_const k (ring_1 k)))
                      2)`;
  (* 26 *)
  `\(qb:A ring) (Vq:num->A->bool) (M:num->A->bool).
     !(q:num). prime q ==> valuation_lies_over qb (Vq q,M q) q`;
  (* 27 *)
  `\(k:K ring) (r:(A->A)->K^2^2) (G':(A->A)group) (top':(A->A)topology).
     discrete_group_module k G' top' (free_module k {i | i < 2})
     (matrix_action k r)`;
  (* 28 *)
  `\(k:K ring) (r:(A->A)->K^2^2) (G':(A->A)group).
     !(f:(num->K)->num->K).
         group_module_homomorphism k G'
         (free_module k {i | i < 2},free_module k {i | i < 2})
         (matrix_action k r,matrix_action k r)
         f
         ==> (?(lam:K).
                  lam IN ring_carrier k /\
                  (!(y:num->K).
                       y IN group_carrier (FST (free_module k {i | i < 2}))
                       ==> 
                       f y = SND (free_module k {i | i < 2}) lam y))`;
  (* 29 *)
  `\(k:K ring) (r:(A->A)->K^2^2) (G':(A->A)group) (top':(A->A)topology)
    (d:num).
     isomorphic_module k
     (group_continuous_cohomology G' top'
      (hom_module k (free_module k {i | i < 2},free_module k {i | i < 2}))
      (hom_module_action G' (free_module k {i | i < 2}) (matrix_action k r)
      (matrix_action k r))
      1,
      free_module k {i | i < d})`;
  (* 30 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (p:num) (Vq:num->A->bool)
    (M:num->A->bool).
     flat_galois_module
     (subring_generated qb
      (Vq p INTER
       fixed_field qb
       (group_carrier
       (decomposition_group (subfield_generated qb {},qb) I
       (M p INTER ring_carrier (ring_of_integers qb))))),
      qb)
     I
     (FST (free_module k {i | i < 2}))
     (matrix_action k r)`;
  (* 31 *)
  `\(k:K ring) (l:L ring) (pl:L->K). residue_map (l,k) pl`;
  (* 32 *)
  `\(l:L ring). noetherian_ring l`;
  (* 33 *)
  `\(k:K ring) (l:L ring) (pl:L->K).
     adically_complete l (ring_kernel (l,k) pl)`;
  (* 34 *)
  `\(l:L ring). PID l`;
  (* 35 *)
  `\(l:L ring). ~field l`;
  (* 36 *)
  `\(k:K ring) (r:(A->A)->K^2^2) (G':(A->A)group) (l:L ring) (pl:L->K)
    (delta':(A->A)->L).
     !(g:A->A).
         g IN group_carrier G'
         ==> delta' g IN ring_carrier l /\
             module_det k (free_module k {i | i < 2}) (matrix_action k r g) =
             pl (delta' g)`;
  (* 37 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (p:num) (Vq:num->A->bool)
    (M:num->A->bool) (pl:L->K).
     flat_tangent_bound qb (Vq p,M p) k (matrix_action k r) pl`;
  (* 38 *)
  `\(qb:A ring) (Sp:(A->bool)->bool) (Smin:num->bool).
     !(P:A->bool).
         P IN Sp
         ==> (?(q:num).
                  q IN Smin /\
                  P =
                  ideal_generated
                  (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb q})`;
  (* 39 *)
  `\(res:(A->A)->A->A) (delta':(A->A)->L).
     !(f:A->A). delta' f = delta' (res f)`;
  (* 40 *)
  `\(qb:A ring) (p:num) (res:(A->A)->A->A) (l:L ring) (delta':(A->A)->L).
     !(f:A->A) (e:num) (c:num).
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I) /\
         (!(z:A).
              z IN ring_carrier qb /\ ring_pow qb z (p EXP e) = ring_1 qb
              ==> f z = ring_pow qb z c)
         ==> ring_sub l (delta' (res f)) (ring_of_num l c) IN
             ideal_generated l {ring_of_num l (p EXP e)}`;
  (* 41 *)
  `\(Smin:num->bool) (p:num) (ni:num) (qi:num->num).
     !(j:num). j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)`;
  (* 42 *)
  `\(ni:num) (qi:num->num).
     !(i:num) (j:num). i < j /\ j < ni ==> ~(qi i = qi j)`;
  (* 43 *)
  `\(k:K ring) (ni:num) (ThI:num->T ring) (pTI:num->T->K).
     residue_map (ThI ni,k) (pTI ni)`;
  (* 44 *)
  `\(l:L ring) (ni:num) (ThI:num->T ring) (hTI:num->L->T).
     ring_homomorphism (l,ThI ni) (hTI ni)`;
  (* 45 *)
  `\(l:L ring) (pl:L->K) (ni:num) (hTI:num->L->T) (pTI:num->T->K).
     !(c:L). c IN ring_carrier l ==> pTI ni (hTI ni c) = pl c`;
  (* 46 *)
  `\(ni:num) (ThI:num->T ring). noetherian_ring (ThI ni)`;
  (* 47 *)
  `\(k:K ring) (ni:num) (ThI:num->T ring) (pTI:num->T->K).
     adically_complete (ThI ni) (ring_kernel (ThI ni,k) (pTI ni))`;
  (* 48 *)
  `\(l:L ring) (ni:num) (ThI:num->T ring) (hTI:num->L->T).
     ?(s:T->bool).
         FINITE s /\
         module_basis l
         (ring_additive_group (ThI ni),
          (\(c:L) (t:T). ring_mul (ThI ni) (hTI ni c) t))
         s`;
  (* 49 *)
  `\(ni:num) (ThI:num->T ring) (MoI:num->X group) (eTI:num->T->X->X).
     module (ThI ni) (MoI ni,eTI ni)`;
  (* 50 *)
  `\(ni:num) (MoI:num->X group).
     ~(group_carrier (MoI ni) = {group_id (MoI ni)})`;
  (* 51 *)
  `\(l:L ring) (ni:num) (hTI:num->L->T) (MoI:num->X group)
    (eTI:num->T->X->X).
     ?(s:X->bool).
         FINITE s /\
         module_basis l (MoI ni,(\(c:L) (x:X). eTI ni (hTI ni c) x)) s`;
  (* 52 *)
  `\(qb:A ring) (k:K ring) (ni:num) (ThI:num->T ring) (pTI:num->T->K)
    (rT:num->(A->A)->T^2^2).
     galois_rep_adic (subfield_generated qb {},qb) I (ThI ni)
     (ring_kernel (ThI ni,k) (pTI ni))
     (rT ni)`;
  (* 53 *)
  `\(qb:A ring) (Smin:num->bool) (ni:num) (qi:num->num) (ThI:num->T ring)
    (rT:num->(A->A)->T^2^2).
     !(q:num).
         prime q /\
         ~(q IN Smin) /\
         (!(j:num). ni <= j /\ j < ni ==> ~(q = qi j))
         ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group (ThI ni))
             (rT ni)
             q`;
  (* 54 *)
  `\(qb:A ring) (r:(A->A)->K^2^2) (ni:num) (pTI:num->T->K)
    (rT:num->(A->A)->T^2^2).
     !(f:A->A).
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_map (pTI ni) (rT ni f) = r f`;
  (* 55 *)
  `\(qb:A ring) (k:K ring) (p:num) (ni:num) (ThI:num->T ring)
    (pTI:num->T->K) (rT:num->(A->A)->T^2^2).
     galois_rep_det_cyclotomic (subfield_generated qb {},qb) I (ThI ni)
     (ring_kernel (ThI ni,k) (pTI ni))
     (rT ni)
     p`;
  (* 56 *)
  `\(qb:A ring) (k:K ring) (p:num) (ni:num) (ThI:num->T ring)
    (pTI:num->T->K) (rT:num->(A->A)->T^2^2).
     galois_rep_flat_at (subfield_generated qb {},qb) I (ThI ni)
     (ring_kernel (ThI ni,k) (pTI ni))
     (rT ni)
     p`;
  (* 57 *)
  `\(qb:A ring) (Smin:num->bool) (p:num) (ni:num) (ThI:num->T ring)
    (rT:num->(A->A)->T^2^2).
     !(q:num).
         q IN Smin /\ ~(q = p)
         ==> galois_rep_unipotent_on_inertia_at
             (subfield_generated qb {},qb)
             I
             (ThI ni)
             (rT ni)
             q`;
  (* 58 *)
  `\(qb:A ring) (ni:num) (FrI:num->(A->A)->bool).
     FrI ni SUBSET
     group_carrier (galois_group (subfield_generated qb {},qb) I)`;
  (* 59 *)
  `\(l:L ring) (ni:num) (ThI:num->T ring) (hTI:num->L->T)
    (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool).
     ring_carrier
     (subring_generated (ThI ni)
     (IMAGE (hTI ni) (ring_carrier l) UNION
      {ring_add (ThI ni) (rT ni g$1$1) (rT ni g$2$2) | g | 
      g IN FrI ni})) =
     ring_carrier (ThI ni)`;
  (* 60 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
    (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
    (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
    (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (ThI:num->T ring)
    (hTI:num->L->T) (pTI:num->T->K) (rT:num->(A->A)->T^2^2)
    (MoI:num->X group) (eTI:num->T->X->X).
     !(Iq:num->(A->A)->bool) (qn:num->num) (om:num->(A->A)->int)
         (kq:num->num)
             (QbT:num->(T->bool)ring#(L->T->bool)#((T->bool)->K)->((A->A)->
                 (num->T->bool)->num->T->bool)->bool) (rhoS:(A->A)->T^2^2).
         (!(q:num).
              Iq q =
              group_carrier
              (inertia_group (subfield_generated qb {},qb) I
               (subring_generated qb (Vq q))
              (M q))) /\
         (!(q:num). qn q = q) /\
         (!(q:num). om q = cyclotomic_character qb q) /\
         (!(q:num). kq q = index p (q - 1)) /\
         (!(v:num).
              QbT v =
              (if v = p
               then \(x:(T->bool)ring#(L->T->bool)#((T->bool)->K))
                   (rho:(A->A)->(num->T->bool)->num->T->bool).
                        flat_condition
                        (subring_generated qb
                         (Vq v INTER
                         fixed_field qb
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb))))),
                         qb)
                        I
                        2
                        x
                        rho /\
                        kernel_condition
                        (decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)))
                        2
                        {h | 
                        h subgroup_of
                        decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)) /\
                        open_in
                        (subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                        (group_carrier
                        (decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)))))
                        h}
                        x
                        rho
               else \(x:(T->bool)ring#(L->T->bool)#((T->bool)->K))
                   (rho:(A->A)->(num->T->bool)->num->T->bool).
                        unipotent_condition 2
                        (group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                        (M v)))
                        x
                        rho /\
                        kernel_condition
                        (decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)))
                        2
                        {h | 
                        h subgroup_of
                        decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)) /\
                        open_in
                        (subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                        (group_carrier
                        (decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb)))))
                        h}
                        x
                        rho)) /\
         (!(f:A->A).
              f IN
              group_carrier (galois_group (subfield_generated qb {},qb) I)
              ==> rhoS (res f) = rT ni f) /\
         (!(f:A->A). rhoS f = rhoS (res f))
         ==> (!(n:num) (Q:num->bool) (Tav:num->bool) (G:(A->A)group)
             (iv:num->(A->A)->A->A) (delta:(A->A)->L)
                 (J:num->((num->num)->L)->bool)
                     (xq:num->((A->A)->(num->((num->num)->L)->bool)->num->
                         ((num->num)->L)->bool)->bool) (en:num->num)
                           (gen:num->int)
                           (rho:(A->A)->(num->((num->num)->L)->bool)^2^2)
                           (eps:(num->((num->num)->L)->bool)->num->((num->
                           num)->L)->bool)
                           (io:((num->num)->L)->num->((num->num)->L)->bool)
                           (u:(num->((num->num)->L)->bool)->T)
                           (J':num->((num->num)->L)->bool)
                           (xi':num->((A->A)->(num->((num->num)->L)->bool)->
                           num->((num->num)->L)->bool)->bool).
                  ~(n = 0) /\
                  (FINITE Q /\
                   CARD Q =
                   module_dimension k
                   (group_continuous_cohomology
                    (galois_group
                     (subfield_generated qb {},
                      subfield_generated qb
                      (maximal_unramified_outside
                       (subfield_generated qb {},qb)
                       I
                      Sp))
                    I)
                    (krull_topology
                     (subfield_generated qb {},
                      subfield_generated qb
                      (maximal_unramified_outside
                       (subfield_generated qb {},qb)
                       I
                      Sp))
                    I)
                    (dual_module k
                    (trace_zero_module k (free_module k {i | i < 2})))
                    (hom_module_action
                     (galois_group
                      (subfield_generated qb {},
                       subfield_generated qb
                       (maximal_unramified_outside
                        (subfield_generated qb {},qb)
                        I
                       Sp))
                     I)
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action
                      (galois_group
                       (subfield_generated qb {},
                        subfield_generated qb
                        (maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                        Sp))
                      I)
                      (free_module k {i | i < 2})
                      (matrix_action k r)
                     (matrix_action k r))
                    (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g))))
                   1) /\
                   (!(q:num).
                        q IN Q
                        ==> 
                        prime q /\
                        ~(q IN Tav) /\
                        (q == 1) (mod (p EXP n)) /\
                        ~(ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb q} IN
                         Sp) /\
                        galois_rep_unramified_at
                        (subfield_generated qb {},qb)
                        I
                        (general_linear_group k)
                        r
                        q /\
                        (!(v:A->bool) (m:A->bool) (f:A->A).
                         valuation_lies_over qb (v,m) q /\
                         is_frobenius_at (subfield_generated qb {},qb) I
                         (v,m)
                         q
                         f
                         ==> 
                         (?(x:K) (y:K).
                         x IN ring_carrier k /\
                         y IN ring_carrier k /\
                         ~
                         (x = y) /\
                         ring_matrix_trace k (r f) = ring_add k x y /\
                         ring_matrix_det k (r f) = ring_mul k x y))) /\
                   (!(Gv:num->(A->A)group) (topv:num->(A->A)topology)
                       (iv:num->(A->A)->A->A) (Sw:num->bool)
                           (Ls:num->(((num->A->A)->((num->K)->num->K)->K)->
                           bool)->bool).
                        (!(v:num).
                         v IN Sw UNION Q
                         ==> 
                         profinite_group (Gv v) (topv v) /\
                         group_homomorphism
                         (Gv v,
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (iv v) /\
                         continuous_map
                         (topv v,
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (iv v)) /\
                        (!(q:num).
                         q IN Q
                         ==> 
                         (?(v:A->bool) (m:A->bool).
                         valuation_lies_over qb (v,m) q /\
                         IMAGE
                         (\(f:A->A) (x:A).
                         if 
                        x IN
                        maximal_unramified_outside
                        (subfield_generated qb {},qb)
                        I
                        (Sp UNION
                         {
                         ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})
                         then 
                        f x
                         else x)
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (m INTER ring_carrier
                           (ring_of_integers qb)))) SUBSET
                         IMAGE (iv q) (group_carrier (Gv q)))) /\
                        (!(v:num).
                         v IN Sw
                         ==> 
                         Ls v =
                         group_carrier
                         (FST
                         (
                         group_continuous_cohomology (Gv v) (topv v)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (\(g:A->A).
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g)))
                         (iv v g))
                         1))) /\
                        (!(v:num).
                         v IN Q
                         ==> 
                         Ls v =
                         {
                         group_id
                         (FST
                         (
                         group_continuous_cohomology (Gv v) (topv v)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (\(g:A->A).
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g)))
                         (iv v g))
                         1))})
                        ==> 
                        module_dimension k
                        (subgroup_generated
                         (FST
                         (
                         group_continuous_cohomology
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g))))
                         1))
                         {y | 
                         y IN
                         group_carrier
                         (FST
                         (
                         group_continuous_cohomology
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g))))
                         1)) /\
                         (!(v:num).
                         v IN Sw UNION Q
                         ==> 
                         group_continuous_compatible_cohomology_map (Gv v)
                         (topv v)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (\(g:A->A).
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g)))
                         (iv v g))
                         1
                         (iv v)
                         (\(x:((num->K)->num->K)->K). x)
                         y IN
                         Ls v)},
                         SND
                         (
                         group_continuous_cohomology
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (
                         dual_module k
                         (trace_zero_module k (free_module k {i | i < 2})))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (
                         hom_module_action
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         (free_module k {i | i < 2})
                         (matrix_action k r)
                         (matrix_action k r))
                         (\(g:A->A).
                         ring_mul k
                         (ring_of_int k (cyclotomic_character qb p g))))
                         1)) =
                        0)) /\
                  G =
                  galois_group
                  (subfield_generated qb {},
                   subfield_generated qb
                   (maximal_unramified_outside (subfield_generated qb {},qb)
                    I
                   (Sp UNION
                    {ideal_generated
                     (ring_of_integers (subfield_generated qb {}))
                     {ring_of_num qb t} | 
                    t IN Q})))
                  I /\
                  (!(v:num).
                       iv v =
                       (\(f:A->A) (x:A).
                         if 
                        x IN
                        maximal_unramified_outside
                        (subfield_generated qb {},qb)
                        I
                        (Sp UNION
                         {
                         ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})
                         then 
                        f x
                         else x)) /\
                  (!(g:A->A). delta g = delta' (res g)) /\
                  deformation_procouple G' 2 k (matrix_action k r) (l,pl)
                  {i | i < d}
                  J'
                  xi' /\
                  (!(b:(T->bool)ring) (hb:L->T->bool) (pb:(T->bool)->K).
                       artinian_local_algebra (l,k,pl) (b,hb,pb)
                       ==> 
                       (!(et:((A->A)->(num->T->bool)->num->T->bool)->bool).
                         et IN
                         deformations_cond G' 2 k (matrix_action k r)
                         (b,hb,pb)
                         (\(x:(T->bool)ring#(L->T->bool)#((T->bool)->K))
                           (rho:(A->A)->(num->T->bool)->num->T->bool).
                         fixed_determinant G' 2 delta' x rho /\
                         family_condition Smin
                         (\(v:num). restriction_condition res (QbT v))
                         x
                         rho /\
                         kernel_condition G' 2
                         {h | 
                         h subgroup_of G' /\ open_in top' h}
                         x
                         rho)
                         ==> 
                         (?(q:num) (u:((num->num)->L)->T->bool).
                         powser_morphism (l,pl) {i | i < d} (b,hb,pb) u /\
                         J' q SUBSET
                         ring_kernel (powser_ring l {i | i < d},b) u /\
                         deformations_map G' 2 k (matrix_action k r)
                         (quotient_ring (powser_ring l {i | i < d}) (J' q))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' q)
                         u)
                         (xi' q) =
                         et)) /\
                       (!(q:num) (q':num) (u:((num->num)->L)->T->bool)
                           (u':((num->num)->L)->T->bool).
                         powser_morphism (l,pl) {i | i < d} (b,hb,pb) u /\
                         powser_morphism (l,pl) {i | i < d} (b,hb,pb) u' /\
                         J' q SUBSET
                         ring_kernel (powser_ring l {i | i < d},b) u /\
                         J' q' SUBSET
                         ring_kernel (powser_ring l {i | i < d},b) u' /\
                         deformations_map G' 2 k (matrix_action k r)
                         (quotient_ring (powser_ring l {i | i < d}) (J' q))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' q)
                         u)
                         (xi' q) =
                         deformations_map G' 2 k (matrix_action k r)
                         (quotient_ring (powser_ring l {i | i < d}) (J' q'))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' q')
                         u')
                         (xi' q')
                         ==> 
                         (!(g:(num->num)->L).
                         g IN ring_carrier (powser_ring l {i | i < d})
                         ==> 
                         u g = u' g))) /\
                  (deformation_procouple
                   (galois_group
                    (subfield_generated qb {},
                     subfield_generated qb
                     (maximal_unramified_outside
                      (subfield_generated qb {},qb)
                      I
                     (Sp UNION
                      {ideal_generated
                       (ring_of_integers (subfield_generated qb {}))
                       {ring_of_num qb t} | 
                      t IN Q})))
                   I)
                   2
                   k
                   (matrix_action k r)
                   (l,pl)
                   {i | i < CARD Q}
                   J
                   xq /\
                   (!(b:(((num->num)->L)->bool)ring)
                       (hb:L->((num->num)->L)->bool)
                           (pb:(((num->num)->L)->bool)->K).
                        artinian_local_algebra (l,k,pl) (b,hb,pb)
                        ==> 
                        (!(et:((A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool)->bool).
                         et IN
                         deformations_cond
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (b,hb,pb)
                         (\(x:(((num->num)->L)->bool)ring#(L->((num->num)->
                           L)->bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         fixed_determinant
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         delta
                         x
                         rho /\
                         family_condition Smin
                         (\(v:num).
                         restriction_condition (iv v)
                         (
                         if 
                        v = p
                         then 
                        \(x:(((num->num)->L)->bool)ring#(L->((num->num)->L)->
                           bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         flat_condition
                         (subring_generated qb
                         (Vq v INTER
                         fixed_field qb
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb))))),
                         qb)
                         I
                         2
                         x
                         rho /\
                         kernel_condition
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))
                         2
                         {h | 
                         h subgroup_of
                         decomposition_group (subfield_generated qb {},qb) I
                         (M v INTER ring_carrier (ring_of_integers qb)) /\
                         open_in
                         (
                         subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))))
                         h}
                         x
                         rho
                         else 
                        \(x:(((num->num)->L)->bool)ring#(L->((num->num)->L)->
                           bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         unipotent_condition 2
                         (group_carrier
                         (
                         inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                         (M v)))
                         x
                         rho /\
                         kernel_condition
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))
                         2
                         {h | 
                         h subgroup_of
                         decomposition_group (subfield_generated qb {},qb) I
                         (M v INTER ring_carrier (ring_of_integers qb)) /\
                         open_in
                         (
                         subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))))
                         h}
                         x
                         rho))
                         x
                         rho /\
                         kernel_condition
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         {h | 
                         h subgroup_of
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I /\
                         open_in
                         (
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         h}
                         x
                         rho)
                         ==> 
                         (?(q:num)
                           (u:((num->num)->L)->((num->num)->L)->bool).
                         powser_morphism (l,pl) {i | i < CARD Q}
                           (b,hb,pb) u /\
                         J q SUBSET
                         ring_kernel (powser_ring l {i | i < CARD Q},b) u /\
                         deformations_map
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (
                         quotient_ring (powser_ring l {i | i < CARD Q})
                         (J q))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < CARD Q})
                         (J q)
                         u)
                         (xq q) =
                         et)) /\
                        (!(q:num) (u:((num->num)->L)->((num->num)->L)->bool).
                         powser_morphism (l,pl) {i | i < CARD Q}
                           (b,hb,pb) u /\
                         J q SUBSET
                         ring_kernel (powser_ring l {i | i < CARD Q},b) u
                         ==> 
                         deformations_map
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (
                         quotient_ring (powser_ring l {i | i < CARD Q})
                         (J q))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < CARD Q})
                         (J q)
                         u)
                         (xq q) IN
                         deformations_cond
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (b,hb,pb)
                         (\(x:(((num->num)->L)->bool)ring#(L->((num->num)->
                           L)->bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         fixed_determinant
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         delta
                         x
                         rho /\
                         family_condition Smin
                         (\(v:num).
                         restriction_condition (iv v)
                         (
                         if 
                        v = p
                         then 
                        \(x:(((num->num)->L)->bool)ring#(L->((num->num)->L)->
                           bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         flat_condition
                         (subring_generated qb
                         (Vq v INTER
                         fixed_field qb
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb))))),
                         qb)
                         I
                         2
                         x
                         rho /\
                         kernel_condition
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))
                         2
                         {h | 
                         h subgroup_of
                         decomposition_group (subfield_generated qb {},qb) I
                         (M v INTER ring_carrier (ring_of_integers qb)) /\
                         open_in
                         (
                         subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))))
                         h}
                         x
                         rho
                         else 
                        \(x:(((num->num)->L)->bool)ring#(L->((num->num)->L)->
                           bool)#((((num->num)->L)->bool)->K))
                           (rho:(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         unipotent_condition 2
                         (group_carrier
                         (
                         inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                         (M v)))
                         x
                         rho /\
                         kernel_condition
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))
                         2
                         {h | 
                         h subgroup_of
                         decomposition_group (subfield_generated qb {},qb) I
                         (M v INTER ring_carrier (ring_of_integers qb)) /\
                         open_in
                         (
                         subtopology
                         (krull_topology (subfield_generated qb {},qb) I)
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb)))))
                         h}
                         x
                         rho))
                         x
                         rho /\
                         kernel_condition
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         {h | 
                         h subgroup_of
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I /\
                         open_in
                         (
                         krull_topology
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         h}
                         x
                         rho)) /\
                        (!(q:num) (q':num)
                           (u:((num->num)->L)->((num->num)->L)->bool)
                           (u':((num->num)->L)->((num->num)->L)->bool).
                         powser_morphism (l,pl) {i | i < CARD Q}
                           (b,hb,pb) u /\
                         powser_morphism (l,pl) {i | i < CARD Q} (b,hb,pb)
                         u' /\
                         J q SUBSET
                         ring_kernel (powser_ring l {i | i < CARD Q},b) u /\
                         J q' SUBSET
                         ring_kernel (powser_ring l {i | i < CARD Q},b) u' /\
                         deformations_map
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (
                         quotient_ring (powser_ring l {i | i < CARD Q})
                         (J q))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < CARD Q})
                         (J q)
                         u)
                         (xq q) =
                         deformations_map
                         (
                         galois_group
                         (subfield_generated qb {},
                         subfield_generated qb
                         (
                         maximal_unramified_outside
                         (subfield_generated qb {},qb)
                         I
                         (Sp UNION
                         {ideal_generated
                         (ring_of_integers (subfield_generated qb {}))
                         {ring_of_num qb t} | 
                         t IN Q})))
                         I)
                         2
                         k
                         (matrix_action k r)
                         (
                         quotient_ring (powser_ring l {i | i < CARD Q})
                         (J q'))
                         b
                         pb
                         (
                         ring_quotient_lift (powser_ring l {i | i < CARD Q})
                         (J q')
                         u')
                         (xq q')
                         ==> 
                         (!(g:(num->num)->L).
                         g IN ring_carrier (powser_ring l {i | i < CARD Q})
                         ==> 
                         u g = u' g)))) /\
                  (!(j:num). j < CARD Q ==> en j IN Q) /\
                  (!(v:num). v IN Q ==>
                      (?(j:num). j < CARD Q /\ en j = v)) /\
                  (!(q:num).
                       prime q
                       ==> 
                       gen q IN
                       group_carrier (unit_group (integer_mod_ring q)) /\
                       (!(z:int).
                         z IN
                         group_carrier (unit_group (integer_mod_ring q))
                         ==> 
                         (?(a:num).
                         z =
                         group_pow (unit_group (integer_mod_ring q)) (gen q)
                         a))) /\
                  group_homomorphism
                  (G,
                   general_linear_group
                   (filtered_completion_ring
                    (powser_ring l {i | i < CARD Q})
                   J))
                  rho /\
                  (!(q:num) (g:A->A).
                       g IN group_carrier G
                       ==> 
                       ring_matrix_map
                       (ring_quotient_lift (powser_ring l {i | i < CARD Q})
                        (J q)
                       (powser_residue pl))
                       (ring_matrix_map
                        (\(x:num->((num->num)->L)->bool). x q)
                       (rho g)) =
                       r g) /\
                  (!(q:num).
                       xq q =
                       deformation_class G 2 k (matrix_action k r)
                       (quotient_ring (powser_ring l {i | i < CARD Q})
                       (J q))
                       (ring_quotient_lift (powser_ring l {i | i < CARD Q})
                        (J q)
                       (powser_residue pl))
                       (matrix_action
                        (quotient_ring (powser_ring l {i | i < CARD Q})
                        (J q))
                       (\(g:A->A).
                         ring_matrix_map
                         (\(x:num->((num->num)->L)->bool). x q)
                         (rho g)))) /\
                  ring_epimorphism
                  (filtered_completion_ring (powser_ring l {i | i < CARD Q})
                   J,
                   filtered_completion_ring (powser_ring l {i | i < d}) J')
                  eps /\
                  (!(c:L).
                       c IN ring_carrier l
                       ==> 
                       eps
                       (filtered_completion_ring_map
                        (powser_ring l {i | i < CARD Q})
                        J
                       (poly_const l c)) =
                       filtered_completion_ring_map
                       (powser_ring l {i | i < d})
                       J'
                       (poly_const l c)) /\
                  (!(m:num).
                       ?(q:num).
                         powser_morphism (l,pl) {i | i < CARD Q}
                         (quotient_ring (powser_ring l {i | i < d}) (J' m),
                         ring_coset (powser_ring l {i | i < d}) (J' m) o
                         poly_const l,
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' m)
                         (powser_residue pl))
                         (\(y:(num->num)->L).
                         eps
                         (
                         filtered_completion_ring_map
                         (powser_ring l {i | i < CARD Q})
                         J
                         y)
                         m) /\
                         J q SUBSET
                         ring_kernel
                         (powser_ring l {i | i < CARD Q},
                         quotient_ring (powser_ring l {i | i < d}) (J' m))
                         (\(y:(num->num)->L).
                         eps
                         (
                         filtered_completion_ring_map
                         (powser_ring l {i | i < CARD Q})
                         J
                         y)
                         m) /\
                         (!(rho':(A->A)->(num->((num->num)->L)->bool)->num->
                           ((num->num)->L)->bool).
                         rho' IN xi' m
                         ==> 
                         deformations_map G 2 k (matrix_action k r)
                         (
                         quotient_ring (powser_ring l {i | i < CARD Q})
                         (J q))
                         (quotient_ring (powser_ring l {i | i < d}) (J' m))
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' m)
                         (powser_residue pl))
                         (
                         ring_quotient_lift (powser_ring l {i | i < CARD Q})
                         (J q)
                         (\(y:(num->num)->L).
                         eps
                         (
                         filtered_completion_ring_map
                         (powser_ring l {i | i < CARD Q})
                         J
                         y)
                         m))
                         (xq q) =
                         deformation_class G 2 k (matrix_action k r)
                         (quotient_ring (powser_ring l {i | i < d}) (J' m))
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' m)
                         (powser_residue pl))
                         (\(g:A->A). rho' (res g)))) /\
                  ring_homomorphism
                  (powser_ring l {i | i < CARD Q},
                   filtered_completion_ring (powser_ring l {i | i < CARD Q})
                   J)
                  io /\
                  (!(c:L).
                       c IN ring_carrier l
                       ==> 
                       io (poly_const l c) =
                       filtered_completion_ring_map
                       (powser_ring l {i | i < CARD Q})
                       J
                       (poly_const l c)) /\
                  (!(j:num).
                       j < CARD Q
                       ==> 
                       io
                       (ring_sub (powser_ring l {i | i < CARD Q})
                        (ring_pow (powser_ring l {i | i < CARD Q})
                         (
                         ring_add (powser_ring l {i | i < CARD Q})
                         (ring_1 (powser_ring l {i | i < CARD Q}))
                         (poly_var l j))
                        (p EXP kq (en j)))
                       (ring_1 (powser_ring l {i | i < CARD Q}))) =
                       ring_0
                       (filtered_completion_ring
                        (powser_ring l {i | i < CARD Q})
                       J)) /\
                  (!(j:num).
                       j < CARD Q
                       ==> 
                       eps (io (poly_var l j)) =
                       ring_0
                       (filtered_completion_ring (powser_ring l {i | i < d})
                       J')) /\
                  ring_kernel
                  (filtered_completion_ring (powser_ring l {i | i < CARD Q})
                   J,
                   filtered_completion_ring (powser_ring l {i | i < d}) J')
                  eps =
                  ideal_generated
                  (filtered_completion_ring (powser_ring l {i | i < CARD Q})
                  J)
                  {io (poly_var l j) | 
                  j < CARD Q} /\
                  (!(j:num).
                       j < CARD Q
                       ==> 
                       (?(P:(num->((num->num)->L)->bool)^2^2).
                         P IN
                         group_carrier
                         (general_linear_group
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)) /\
                         (!(a:num) (s:A->A).
                         s IN Iq (en j) /\
                         om (en j) s =
                         group_pow
                         (unit_group (integer_mod_ring (qn (en j))))
                         (gen (en j))
                         a
                         ==> 
                         ring_matrix_mul
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         P
                         (rho (iv (en j) s)) =
                         ring_matrix_mul
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         (
                         ring_mat2
                         (
                         ring_pow
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         (io
                         (
                         ring_add (powser_ring l {i | i < CARD Q})
                         (ring_1 (powser_ring l {i | i < CARD Q}))
                         (poly_var l j)))
                         a)
                         (ring_0
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J))
                         (ring_0
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J))
                         (
                         ring_pow
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         (
                         ring_inv
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         (io
                         (
                         ring_add (powser_ring l {i | i < CARD Q})
                         (ring_1 (powser_ring l {i | i < CARD Q}))
                         (poly_var l j))))
                         a))
                         P))) /\
                  ring_epimorphism
                  (filtered_completion_ring (powser_ring l {i | i < d}) J',
                   ThI ni)
                  u /\
                  (!(c:L).
                       c IN ring_carrier l
                       ==> 
                       u
                       (filtered_completion_ring_map
                        (powser_ring l {i | i < d})
                        J'
                       (poly_const l c)) =
                       hTI ni c) /\
                  (!(m:num).
                       ?(q:num) (uq:((num->num)->L)->T->bool).
                         powser_morphism (l,pl) {i | i < d}
                         (quotient_ring (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)),
                         ring_coset (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)) o
                         hTI ni,
                         ring_quotient_lift (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m))
                         (pTI ni))
                         uq /\
                         J' q SUBSET
                         ring_kernel
                         (powser_ring l {i | i < d},
                         quotient_ring (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)))
                         uq /\
                         (!(y:(num->num)->L).
                         y IN ring_carrier (powser_ring l {i | i < d})
                         ==> 
                         ring_coset (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m))
                         (u
                         (
                         filtered_completion_ring_map
                         (powser_ring l {i | i < d})
                         J'
                         y)) =
                         uq y) /\
                         deformations_map G' 2 k (matrix_action k r)
                         (quotient_ring (powser_ring l {i | i < d}) (J' q))
                         (
                         quotient_ring (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)))
                         (
                         ring_quotient_lift (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m))
                         (pTI ni))
                         (
                         ring_quotient_lift (powser_ring l {i | i < d})
                         (J' q)
                         uq)
                         (xi' q) =
                         deformation_class G' 2 k (matrix_action k r)
                         (
                         quotient_ring (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)))
                         (
                         ring_quotient_lift (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m))
                         (pTI ni))
                         (
                         matrix_action
                         (
                         quotient_ring (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)))
                         (\(g:A->A).
                         ring_matrix_map
                         (
                         ring_coset (ThI ni)
                         (
                         ideal_pow (ThI ni)
                         (ring_kernel (ThI ni,k) (pTI ni))
                         (SUC m)))
                         (rhoS g))))
                  ==> (?(dm:num) (bm:num->Y)
                      (Mn:Y group#((num->((num->num)->L)->bool)->Y->Y))
                          (lam:Y->X->bool).
                         module
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         Mn /\
                         (!(i:num).
                         i < dm ==> bm i IN group_carrier (FST Mn)) /\
                         (!(x:Y).
                         x IN group_carrier (FST Mn)
                         ==> 
                         (?(c:num->(num->num)->L).
                         (!(i:num).
                         i < dm
                         ==> 
                         c i IN
                         ring_carrier (powser_ring l {i | i < CARD Q})) /\
                         x =
                         group_sum (FST Mn) {i | i < dm}
                         (\(i:num). SND Mn (io (c i)) (bm i)))) /\
                         (!(c:num->(num->num)->L).
                         (!(i:num).
                         i < dm
                         ==> 
                         c i IN
                         ring_carrier (powser_ring l {i | i < CARD Q}))
                         ==> 
                         (group_sum (FST Mn) {i | i < dm}
                         (\(i:num). SND Mn (io (c i)) (bm i)) =
                         group_id (FST Mn) <=>
                         (!(i:num).
                         i < dm
                         ==> 
                         c i IN
                         ideal_generated (powser_ring l {i | i < CARD Q})
                         ({
                         ring_sub (powser_ring l {i | i < CARD Q})
                         (
                         ring_pow (powser_ring l {i | i < CARD Q})
                         (
                         ring_add (powser_ring l {i | i < CARD Q})
                         (ring_1 (powser_ring l {i | i < CARD Q}))
                         (poly_var l j))
                         (p EXP kq (en j)))
                         (ring_1 (powser_ring l {i | i < CARD Q})) | j | 
                         j <
                         CARD Q} UNION
                         {poly_const l a | a | 
                         a IN
                         ideal_pow l (ring_kernel (l,k) pl) n})))) /\
                         group_epimorphism
                         (FST Mn,
                         FST
                         (
                         quotient_module (MoI ni,eTI ni)
                         (
                         module_ideal_pow l
                         (MoI ni,(\(c:L) (x:X). eTI ni (hTI ni c) x))
                         (ring_kernel (l,k) pl)
                         n)))
                         lam /\
                         (!(x:num->((num->num)->L)->bool) (y:Y).
                         x IN
                         ring_carrier
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J) /\
                         y IN group_carrier (FST Mn)
                         ==> 
                         lam (SND Mn x y) =
                         SND
                         (
                         quotient_module (MoI ni,eTI ni)
                         (
                         module_ideal_pow l
                         (MoI ni,(\(c:L) (x:X). eTI ni (hTI ni c) x))
                         (ring_kernel (l,k) pl)
                         n))
                         (u (eps x))
                         (lam y)) /\
                         (!(y:Y).
                         y IN group_carrier (FST Mn)
                         ==> 
                         (lam y =
                         group_id
                         (FST
                         (
                         quotient_module (MoI ni,eTI ni)
                         (
                         module_ideal_pow l
                         (MoI ni,(\(c:L) (x:X). eTI ni (hTI ni c) x))
                         (ring_kernel (l,k) pl)
                         n))) <=>
                         y IN
                         module_ideal_product
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         Mn
                         (
                         ideal_generated
                         (
                         filtered_completion_ring
                         (powser_ring l {i | i < CARD Q})
                         J)
                         {
                         io (poly_var l i) | 
                         i < CARD Q})
                         (group_carrier (FST Mn))))))`;
  (* 61 *)
  `INFINITE (:T)`;
  (* 62 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
    (M:num->A->bool) (l:L ring) (pl:L->K) (ni:num) (qi:num->num)
    (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
    (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
    (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L) (imI:num->X->X)
    (jmI:num->X->X) (dlI:num->T).
     !(kk:num).
         kk < ni
         ==> residue_map (ThI kk,k) (pTI kk) /\
             ring_homomorphism (l,ThI kk) (hTI kk) /\
             (!(c:L). c IN ring_carrier l ==> pTI kk (hTI kk c) = pl c) /\
             noetherian_ring (ThI kk) /\
             adically_complete (ThI kk) (ring_kernel (ThI kk,k) (pTI kk)) /\
             (?(b:T->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThI kk),
                   (\(c:L) (t:T). ring_mul (ThI kk) (hTI kk c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThI kk)
             (ring_kernel (ThI kk,k) (pTI kk))
             (rT kk) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). kk <= j /\ j < ni ==> ~(q = qi j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThI kk))
                      (rT kk)
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTI kk) (rT kk f) = r f) /\
             galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
             (ThI kk)
             (ring_kernel (ThI kk,k) (pTI kk))
             (rT kk)
             p /\
             galois_rep_flat_at (subfield_generated qb {},qb) I (ThI kk)
             (ring_kernel (ThI kk,k) (pTI kk))
             (rT kk)
             p /\
             (!(q:num).
                  q IN Smin /\ ~(q = p)
                  ==> galois_rep_unipotent_on_inertia_at
                      (subfield_generated qb {},qb)
                      I
                      (ThI kk)
                      (rT kk)
                      q) /\
             ring_homomorphism (ThI kk,l) (piTI kk) /\
             (!(c:L). c IN ring_carrier l ==> piTI kk (hTI kk c) = c) /\
             (!(t:T).
                  t IN ring_carrier (ThI kk) ==> pl
                      (piTI kk t) = pTI kk t) /\
             ~(IMAGE (piTI kk)
               {a | a IN ring_carrier (ThI kk) /\
                    (!(b:T).
                         b IN ring_kernel (ThI kk,l) (piTI kk)
                         ==> 
                         ring_mul (ThI kk) a b = ring_0 (ThI kk))} =
               {ring_0 l}) /\
             module (ThI kk) (MoI kk,eTI kk) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoI kk,(\(c:L) (x:X). eTI kk (hTI kk c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoI kk)
                  ==> module_homomorphism l
                      ((MoI kk,(\(c:L) (x:X). eTI kk (hTI kk c) x)),
                       ring_module l)
                      (BI kk x)) /\
             (!(y:X).
                  y IN group_carrier (MoI kk)
                  ==> module_homomorphism l
                      ((MoI kk,(\(c:L) (x:X). eTI kk (hTI kk c) x)),
                       ring_module l)
                      (\(x:X). BI kk x y)) /\
             (!(a:T) (x:X) (y:X).
                  a IN ring_carrier (ThI kk) /\
                  x IN group_carrier (MoI kk) /\
                  y IN group_carrier (MoI kk)
                  ==> BI kk (eTI kk a x) y = BI kk x (eTI kk a y)) /\
             (!(x:X).
                  x IN group_carrier (MoI kk) /\
                  (!(y:X).
                       y IN group_carrier (MoI kk) ==> BI kk x y = ring_0 l)
                  ==> x = group_id (MoI kk)) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoI kk,(\(c:L) (x:X). eTI kk (hTI kk c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoI kk) /\
                         (!(y:X).
                         y IN group_carrier
                           (MoI kk) ==> BI kk x y = h y))) /\
             FrI kk SUBSET
             group_carrier (galois_group (subfield_generated qb {},qb) I) /\
             ring_carrier
             (subring_generated (ThI kk)
             (IMAGE (hTI kk) (ring_carrier l) UNION
              {ring_add (ThI kk) (rT kk g$1$1) (rT kk g$2$2) | g | 
              g IN
              FrI kk})) =
             ring_carrier (ThI kk) /\
             ~({x | x IN group_carrier (MoI kk) /\
                    (!(a:T).
                         a IN ring_kernel (ThI kk,l) (piTI kk)
                         ==> 
                         eTI kk a x = group_id (MoI kk))} =
               {group_id (MoI kk)}) /\
             module_dimension l (MoI kk,(\(c:L) (x:X). eTI kk
                 (hTI kk c) x)) =
             module_dimension l
             (subgroup_generated (MoI kk)
              {x | x IN group_carrier (MoI kk) /\
                   (!(a:T).
                        a IN ring_kernel (ThI kk,l) (piTI kk)
                        ==> 
                        eTI kk a x = group_id (MoI kk))},
              (\(c:L) (x:X). eTI kk (hTI kk c) x)) *
             module_dimension l
             (ring_additive_group (ThI kk),
              (\(c:L) (t:T). ring_mul (ThI kk) (hTI kk c) t)) /\
             residue_map (ThI (SUC kk),k) (pTI (SUC kk)) /\
             ring_homomorphism (l,ThI (SUC kk)) (hTI (SUC kk)) /\
             (!(c:L).
                  c IN ring_carrier l
                  ==> pTI (SUC kk) (hTI (SUC kk) c) = pl c) /\
             noetherian_ring (ThI (SUC kk)) /\
             adically_complete (ThI (SUC kk))
             (ring_kernel (ThI (SUC kk),k) (pTI (SUC kk))) /\
             (?(b:T->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThI (SUC kk)),
                   (\(c:L) (t:T).
                        ring_mul (ThI (SUC kk)) (hTI (SUC kk) c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThI (SUC kk))
             (ring_kernel (ThI (SUC kk),k) (pTI (SUC kk)))
             (rT (SUC kk)) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). SUC kk <= j /\ j < ni ==> ~(q = qi j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThI (SUC kk)))
                      (rT (SUC kk))
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTI (SUC kk)) (rT
                      (SUC kk) f) = r f) /\
             ring_homomorphism (ThI (SUC kk),l) (piTI (SUC kk)) /\
             (!(c:L).
                  c IN ring_carrier l ==> piTI (SUC kk) (hTI
                      (SUC kk) c) = c) /\
             (!(t:T).
                  t IN ring_carrier (ThI (SUC kk))
                  ==> pl (piTI (SUC kk) t) = pTI (SUC kk) t) /\
             ~(IMAGE (piTI (SUC kk))
               {a | a IN ring_carrier (ThI (SUC kk)) /\
                    (!(b:T).
                         b IN ring_kernel (ThI (SUC kk),l) (piTI (SUC kk))
                         ==> 
                         ring_mul (ThI (SUC kk)) a b =
                         ring_0 (ThI (SUC kk)))} =
               {ring_0 l}) /\
             module (ThI (SUC kk)) (MoI (SUC kk),eTI (SUC kk)) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoI (SUC kk),
                   (\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoI (SUC kk))
                  ==> module_homomorphism l
                      ((MoI (SUC kk),
                        (\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x)),
                       ring_module l)
                      (BI (SUC kk) x)) /\
             (!(y:X).
                  y IN group_carrier (MoI (SUC kk))
                  ==> module_homomorphism l
                      ((MoI (SUC kk),
                        (\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x)),
                       ring_module l)
                      (\(x:X). BI (SUC kk) x y)) /\
             (!(a:T) (x:X) (y:X).
                  a IN ring_carrier (ThI (SUC kk)) /\
                  x IN group_carrier (MoI (SUC kk)) /\
                  y IN group_carrier (MoI (SUC kk))
                  ==> BI (SUC kk) (eTI (SUC kk) a x) y =
                      BI (SUC kk) x (eTI (SUC kk) a y)) /\
             (!(x:X).
                  x IN group_carrier (MoI (SUC kk)) /\
                  (!(y:X).
                       y IN group_carrier (MoI (SUC kk))
                       ==> 
                       BI (SUC kk) x y = ring_0 l)
                  ==> x = group_id (MoI (SUC kk))) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoI (SUC kk),
                    (\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoI (SUC kk)) /\
                         (!(y:X).
                         y IN group_carrier (MoI (SUC kk))
                         ==> 
                         BI (SUC kk) x y = h y))) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (decomposition_group (subfield_generated qb {},qb) I
                  (M (qi kk) INTER ring_carrier (ring_of_integers qb))) /\
                  (!(x:A).
                       x IN ring_carrier (ring_of_integers qb)
                       ==> 
                       ring_sub qb (f x) (ring_pow qb x (qi kk)) IN
                       M (qi kk))
                  ==> ~(ring_mul l
                        (ring_sub l (ring_of_num l (qi kk)) (ring_1 l))
                        (ring_sub l
                         (
                         ring_pow l
                         (
                         ring_matrix_trace l
                         (ring_matrix_map (piTI (SUC kk)) (rT (SUC kk) f)))
                         2)
                        (ring_pow l
                         (ring_add l (ring_of_num l (qi kk)) (ring_1 l))
                        2)) =
                        ring_0 l)) /\
             module_homomorphism l
             ((MoI (SUC kk),(\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x)),
              MoI kk,
              (\(c:L) (x:X). eTI kk (hTI kk c) x))
             (imI kk) /\
             module_homomorphism l
             ((MoI kk,(\(c:L) (x:X). eTI kk (hTI kk c) x)),
              MoI (SUC kk),
              (\(c:L) (x:X). eTI (SUC kk) (hTI (SUC kk) c) x))
             (jmI kk) /\
             (!(y:X) (x:X).
                  y IN group_carrier (MoI kk) /\
                  x IN group_carrier (MoI (SUC kk))
                  ==> BI (SUC kk) (jmI kk y) x = BI kk y (imI kk x)) /\
             dlI kk IN ring_carrier (ThI (SUC kk)) /\
             (!(x:X).
                  x IN group_carrier (MoI (SUC kk))
                  ==> jmI kk (imI kk x) = eTI (SUC kk) (dlI kk) x) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (decomposition_group (subfield_generated qb {},qb) I
                  (M (qi kk) INTER ring_carrier (ring_of_integers qb))) /\
                  (!(x:A).
                       x IN ring_carrier (ring_of_integers qb)
                       ==> 
                       ring_sub qb (f x) (ring_pow qb x (qi kk)) IN
                       M (qi kk))
                  ==> ideal_generated l {piTI (SUC kk) (dlI kk)} =
                      ideal_generated l
                      {ring_mul l
                       (ring_sub l (ring_of_num l (qi kk)) (ring_1 l))
                       (ring_sub l
                        (ring_pow l
                         (
                         ring_matrix_trace l
                         (ring_matrix_map (piTI (SUC kk)) (rT (SUC kk) f)))
                        2)
                       (ring_pow l
                        (ring_add l (ring_of_num l (qi kk)) (ring_1 l))
                       2))}) /\
             IMAGE (imI kk)
             {x | x IN group_carrier (MoI (SUC kk)) /\
                  (!(a:T).
                       a IN ring_kernel (ThI (SUC kk),l) (piTI (SUC kk))
                       ==> 
                       eTI (SUC kk) a x = group_id (MoI (SUC kk)))} =
             {x | x IN group_carrier (MoI kk) /\
                  (!(a:T).
                       a IN ring_kernel (ThI kk,l) (piTI kk)
                       ==> 
                       eTI kk a x = group_id (MoI kk))} /\
             (!(g:A->A).
                  g IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_trace l
                      (ring_matrix_map (piTI kk) (rT kk g)) =
                      ring_matrix_trace l
                      (ring_matrix_map (piTI (SUC kk)) (rT (SUC kk) g)))`;
  (* 63 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (p:num).
     galois_rep_ordinary_at (subfield_generated qb {},qb) I k r p`;
  (* 64 *)
  `\(l:L ring) (ThI:num->T ring) (piTI:num->T->L).
     ring_homomorphism (ThI 0,l) (piTI 0)`;
  (* 65 *)
  `\(l:L ring) (hTI:num->L->T) (piTI:num->T->L).
     !(c:L). c IN ring_carrier l ==> piTI 0 (hTI 0 c) = c`;
  (* 66 *)
  `\(pl:L->K) (ThI:num->T ring) (pTI:num->T->K) (piTI:num->T->L).
     !(t:T). t IN ring_carrier (ThI 0) ==> pl (piTI 0 t) = pTI 0 t`;
  (* 67 *)
  `\(l:L ring) (ThI:num->T ring) (piTI:num->T->L).
     ~(IMAGE (piTI 0)
       {a | a IN ring_carrier (ThI 0) /\
            (!(b:T).
                 b IN ring_kernel (ThI 0,l) (piTI 0)
                 ==> ring_mul (ThI 0) a b = ring_0 (ThI 0))} =
       {ring_0 l})`;
  (* 68 *)
  `\(k:K ring) (Tho:T ring) (pTo:T->K). residue_map (Tho,k) pTo`;
  (* 69 *)
  `\(l:L ring) (Tho:T ring) (hTo:L->T). ring_homomorphism (l,Tho) hTo`;
  (* 70 *)
  `\(l:L ring) (pl:L->K) (hTo:L->T) (pTo:T->K).
     !(c:L). c IN ring_carrier l ==> pTo (hTo c) = pl c`;
  (* 71 *)
  `\(Tho:T ring). noetherian_ring Tho`;
  (* 72 *)
  `\(k:K ring) (Tho:T ring) (pTo:T->K).
     adically_complete Tho (ring_kernel (Tho,k) pTo)`;
  (* 73 *)
  `\(l:L ring) (Tho:T ring) (hTo:L->T).
     ?(b:T->bool).
         FINITE b /\
         module_basis l
         (ring_additive_group Tho,(\(c:L) (t:T). ring_mul Tho (hTo c) t))
         b`;
  (* 74 *)
  `\(qb:A ring) (k:K ring) (Tho:T ring) (pTo:T->K) (rTo:(A->A)->T^2^2).
     galois_rep_adic (subfield_generated qb {},qb) I Tho
     (ring_kernel (Tho,k) pTo)
     rTo`;
  (* 75 *)
  `\(qb:A ring) (Smin:num->bool) (ni:num) (qi:num->num) (Tho:T ring)
    (rTo:(A->A)->T^2^2).
     !(q:num).
         prime q /\ ~(q IN Smin) /\ (!(j:num). j < ni ==> ~(q = qi j))
         ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group Tho)
             rTo
             q`;
  (* 76 *)
  `\(qb:A ring) (r:(A->A)->K^2^2) (pTo:T->K) (rTo:(A->A)->T^2^2).
     !(f:A->A).
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_map pTo (rTo f) = r f`;
  (* 77 *)
  `\(qb:A ring) (k:K ring) (p:num) (Tho:T ring) (pTo:T->K)
    (rTo:(A->A)->T^2^2).
     galois_rep_det_cyclotomic (subfield_generated qb {},qb) I Tho
     (ring_kernel (Tho,k) pTo)
     rTo
     p`;
  (* 78 *)
  `\(qb:A ring) (p:num) (Tho:T ring) (rTo:(A->A)->T^2^2).
     galois_rep_ordinary_at (subfield_generated qb {},qb) I Tho rTo p`;
  (* 79 *)
  `\(qb:A ring) (Smin:num->bool) (p:num) (Tho:T ring) (rTo:(A->A)->T^2^2).
     !(q:num).
         q IN Smin /\ ~(q = p)
         ==> galois_rep_unipotent_on_inertia_at
             (subfield_generated qb {},qb)
             I
             Tho
             rTo
             q`;
  (* 80 *)
  `\(l:L ring) (Tho:T ring) (piTo:T->L). ring_homomorphism (Tho,l) piTo`;
  (* 81 *)
  `\(l:L ring) (hTo:L->T) (piTo:T->L).
     !(c:L). c IN ring_carrier l ==> piTo (hTo c) = c`;
  (* 82 *)
  `\(pl:L->K) (Tho:T ring) (pTo:T->K) (piTo:T->L).
     !(t:T). t IN ring_carrier Tho ==> pl (piTo t) = pTo t`;
  (* 83 *)
  `\(l:L ring) (Tho:T ring) (piTo:T->L).
     ~(IMAGE piTo
       {a | a IN ring_carrier Tho /\
            (!(b:T).
                 b IN ring_kernel (Tho,l) piTo
                 ==> ring_mul Tho a b = ring_0 Tho)} =
       {ring_0 l})`;
  (* 84 *)
  `\(Tho:T ring) (Moo:X group) (eTo:T->X->X). module Tho (Moo,eTo)`;
  (* 85 *)
  `\(l:L ring) (hTo:L->T) (Moo:X group) (eTo:T->X->X).
     ?(b:X->bool).
         FINITE b /\ module_basis l (Moo,(\(c:L) (x:X). eTo (hTo c) x)) b`;
  (* 86 *)
  `\(l:L ring) (hTo:L->T) (Moo:X group) (eTo:T->X->X) (Bo:X->X->L).
     !(x:X).
         x IN group_carrier Moo
         ==> module_homomorphism l
             ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
             (Bo x)`;
  (* 87 *)
  `\(l:L ring) (hTo:L->T) (Moo:X group) (eTo:T->X->X) (Bo:X->X->L).
     !(y:X).
         y IN group_carrier Moo
         ==> module_homomorphism l
             ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
             (\(x:X). Bo x y)`;
  (* 88 *)
  `\(Tho:T ring) (Moo:X group) (eTo:T->X->X) (Bo:X->X->L).
     !(a:T) (x:X) (y:X).
         a IN ring_carrier Tho /\
         x IN group_carrier Moo /\
         y IN group_carrier Moo
         ==> Bo (eTo a x) y = Bo x (eTo a y)`;
  (* 89 *)
  `\(l:L ring) (Moo:X group) (Bo:X->X->L).
     !(x:X).
         x IN group_carrier Moo /\
         (!(y:X). y IN group_carrier Moo ==> Bo x y = ring_0 l)
         ==> x = group_id Moo`;
  (* 90 *)
  `\(l:L ring) (hTo:L->T) (Moo:X group) (eTo:T->X->X) (Bo:X->X->L).
     !(h:X->L).
         module_homomorphism l
         ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
         h
         ==> (?(x:X).
                  x IN group_carrier Moo /\
                  (!(y:X). y IN group_carrier Moo ==> Bo x y = h y))`;
  (* 91 *)
  `\(qb:A ring) (Fro:(A->A)->bool).
     Fro SUBSET group_carrier (galois_group (subfield_generated qb {},qb) I)`;
  (* 92 *)
  `\(l:L ring) (Tho:T ring) (hTo:L->T) (rTo:(A->A)->T^2^2)
    (Fro:(A->A)->bool).
     ring_carrier
     (subring_generated Tho
     (IMAGE hTo (ring_carrier l) UNION
      {ring_add Tho (rTo g$1$1) (rTo g$2$2) | 
      g IN Fro})) =
     ring_carrier Tho`;
  (* 93 *)
  `\(l:L ring) (Tho:T ring) (piTo:T->L) (Moo:X group) (eTo:T->X->X).
     ~({x | x IN group_carrier Moo /\
            (!(a:T).
                 a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)} =
       {group_id Moo})`;
  (* 94 *)
  `\(l:L ring) (Tho:T ring) (hTo:L->T) (piTo:T->L) (Moo:X group)
    (eTo:T->X->X).
     module_dimension l (Moo,(\(c:L) (x:X). eTo (hTo c) x)) =
     module_dimension l
     (subgroup_generated Moo
      {x | x IN group_carrier Moo /\
           (!(a:T).
                a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)},
      (\(c:L) (x:X). eTo (hTo c) x)) *
     module_dimension l
     (ring_additive_group Tho,(\(c:L) (t:T). ring_mul Tho (hTo c) t))`;
  (* 95 *)
  `\(ThI:num->T ring) (Mf:X group) (eTf:T->X->X). module (ThI 0) (Mf,eTf)`;
  (* 96 *)
  `\(l:L ring) (hTI:num->L->T) (Mf:X group) (eTf:T->X->X).
     ?(b:X->bool).
         FINITE b /\ module_basis l (Mf,(\(c:L) (x:X). eTf (hTI 0 c) x)) b`;
  (* 97 *)
  `\(l:L ring) (hTI:num->L->T) (Mf:X group) (eTf:T->X->X) (Bf:X->X->L).
     !(x:X).
         x IN group_carrier Mf
         ==> module_homomorphism l
             ((Mf,(\(c:L) (x:X). eTf (hTI 0 c) x)),ring_module l)
             (Bf x)`;
  (* 98 *)
  `\(l:L ring) (hTI:num->L->T) (Mf:X group) (eTf:T->X->X) (Bf:X->X->L).
     !(y:X).
         y IN group_carrier Mf
         ==> module_homomorphism l
             ((Mf,(\(c:L) (x:X). eTf (hTI 0 c) x)),ring_module l)
             (\(x:X). Bf x y)`;
  (* 99 *)
  `\(ThI:num->T ring) (Mf:X group) (eTf:T->X->X) (Bf:X->X->L).
     !(a:T) (x:X) (y:X).
         a IN ring_carrier (ThI 0) /\
         x IN group_carrier Mf /\
         y IN group_carrier Mf
         ==> Bf (eTf a x) y = Bf x (eTf a y)`;
  (* 100 *)
  `\(l:L ring) (Mf:X group) (Bf:X->X->L).
     !(x:X).
         x IN group_carrier Mf /\
         (!(y:X). y IN group_carrier Mf ==> Bf x y = ring_0 l)
         ==> x = group_id Mf`;
  (* 101 *)
  `\(l:L ring) (hTI:num->L->T) (Mf:X group) (eTf:T->X->X) (Bf:X->X->L).
     !(h:X->L).
         module_homomorphism l
         ((Mf,(\(c:L) (x:X). eTf (hTI 0 c) x)),ring_module l)
         h
         ==> (?(x:X).
                  x IN group_carrier Mf /\
                  (!(y:X). y IN group_carrier Mf ==> Bf x y = h y))`;
  (* 102 *)
  `\(ThI:num->T ring) (MoI:num->X group) (eTI:num->T->X->X) (Mf:X group)
    (eTf:T->X->X).
     (?(b:X->bool). FINITE b /\ module_basis (ThI 0) (MoI 0,eTI 0) b)
     ==> (?(b:X->bool). FINITE b /\ module_basis (ThI 0) (Mf,eTf) b)`;
  (* 103 *)
  `\(l:L ring) (hTI:num->L->T) (hTo:L->T) (Moo:X group) (eTo:T->X->X)
    (Mf:X group) (eTf:T->X->X) (im:X->X).
     module_homomorphism l
     ((Mf,(\(c:L) (x:X). eTf (hTI 0 c) x)),
      Moo,
      (\(c:L) (x:X). eTo (hTo c) x))
     im`;
  (* 104 *)
  `\(l:L ring) (hTI:num->L->T) (hTo:L->T) (Moo:X group) (eTo:T->X->X)
    (Mf:X group) (eTf:T->X->X) (jm:X->X).
     module_homomorphism l
     ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),
      Mf,
      (\(c:L) (x:X). eTf (hTI 0 c) x))
     jm`;
  (* 105 *)
  `\(Moo:X group) (Bo:X->X->L) (Mf:X group) (Bf:X->X->L) (im:X->X) (jm:X->X).
     !(y:X) (x:X).
         y IN group_carrier Moo /\ x IN group_carrier Mf
         ==> Bf (jm y) x = Bo y (im x)`;
  (* 106 *)
  `\(ThI:num->T ring) (dl:T). dl IN ring_carrier (ThI 0)`;
  (* 107 *)
  `\(Mf:X group) (eTf:T->X->X) (im:X->X) (jm:X->X) (dl:T).
     !(x:X). x IN group_carrier Mf ==> jm (im x) = eTf dl x`;
  (* 108 *)
  `\(l:L ring) (piTI:num->T->L) (dl:T) (alpha:L).
     ideal_generated l {piTI 0 dl} =
     ideal_generated l {ring_sub l (ring_pow l alpha 2) (ring_1 l)}`;
  (* 109 *)
  `\(l:L ring) (ThI:num->T ring) (piTI:num->T->L) (Tho:T ring) (piTo:T->L)
    (Moo:X group) (eTo:T->X->X) (Mf:X group) (eTf:T->X->X) (im:X->X).
     IMAGE im
     {x | x IN group_carrier Mf /\
          (!(a:T).
               a IN ring_kernel (ThI 0,l)
                   (piTI 0) ==> eTf a x = group_id Mf)} =
     {x | x IN group_carrier Moo /\
          (!(a:T). a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)}`;
  (* 110 *)
  `\(qb:A ring) (l:L ring) (rT:num->(A->A)->T^2^2) (piTI:num->T->L)
    (rTo:(A->A)->T^2^2) (piTo:T->L).
     !(g:A->A).
         g IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_trace l (ring_matrix_map piTo (rTo g)) =
             ring_matrix_trace l (ring_matrix_map (piTI 0) (rT 0 g))`;
  (* 111 *)
  `\(l:L ring) (P0:L^2^2). ring_matrix l P0`;
  (* 112 *)
  `\(l:L ring) (P0:L^2^2). ring_unit l (ring_matrix_det l P0)`;
  (* 113 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (l:L ring) (rTo:(A->A)->T^2^2)
    (piTo:T->L) (P0:L^2^2).
     !(g:A->A).
         g IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M p INTER ring_carrier (ring_of_integers qb)))
         ==> ring_matrix_vector_mul l (ring_matrix_map piTo (rTo g))
             (lambda (i:num). P0$i$1) IN
             ring_vector_line l (lambda (i:num). P0$i$1)`;
  (* 114 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (l:L ring) (rTo:(A->A)->T^2^2)
    (piTo:T->L) (P0:L^2^2).
     !(g:A->A) (x:L^2).
         g IN
         group_carrier
         (inertia_group (subfield_generated qb {},qb) I
          (ring_of_integers qb)
         (M p INTER ring_carrier (ring_of_integers qb))) /\
         ring_vector l x
         ==> ((lambda (i:num).
                   ring_sub l
                   (ring_matrix_vector_mul l (ring_matrix_map piTo (rTo g))
                    x$
                    i)
                   (x$i)):L^2) IN
             ring_vector_line l ((lambda (i:num). P0$i$1):L^2)`;
  (* 115 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (sg:A->A).
     sg IN
     group_carrier
     (decomposition_group (subfield_generated qb {},qb) I
     (M p INTER ring_carrier (ring_of_integers qb)))`;
  (* 116 *)
  `\(l:L ring) (alpha:L). alpha IN ring_carrier l`;
  (* 117 *)
  `\(l:L ring) (rTo:(A->A)->T^2^2) (piTo:T->L) (P0:L^2^2) (alpha:L)
    (sg:A->A).
     !(x:L^2).
         ring_vector l x
         ==> ((lambda (i:num).
                   ring_sub l
                   (ring_matrix_vector_mul l (ring_matrix_map piTo (rTo sg))
                    x$
                    i)
                   (ring_mul l alpha (x$i))):L^2) IN
             ring_vector_line l ((lambda (i:num). P0$i$1):L^2)`;
  (* 118 *)
  `\(l:L ring) (alpha:L).
     ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l)`];;

(* ------------------------------------------------------------------------- *)
(* The term !v1 .. vm. A1 /\ .. /\ An ==> C from a list of antecedents,      *)
(* the variables (given as the binders of an abstraction), the numbers       *)
(* of A1, .., An in the list, and C under an abstraction of its free         *)
(* variables.                                                                *)
(* ------------------------------------------------------------------------- *)

let ml_rt_chain_texts_term (ants:term list) (vs:term) (ns:int list)
                           (c:term) : term =
  list_mk_forall(fst(strip_abs vs),
    mk_imp(list_mk_conj(map (fun n -> el (n - 1) ants) ns),
           snd(strip_abs c)));;

(* ------------------------------------------------------------------------- *)
(* One chain of insert rungs; flat at p.                                     *)
(* ------------------------------------------------------------------------- *)

let ml_rt_top_flat_text =
  ml_rt_chain_texts_term ml_rt_chain_texts_ants
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
     (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
     (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
     (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (qi:num->num)
     (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
     (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
     (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
     (imI:num->X->X) (jmI:num->X->X) (dlI:num->T). T`
   (1--62)
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
     (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (ThI:num->T ring)
     (hTI:num->L->T) (rT:num->(A->A)->T^2^2).
      !(rw:(A->A)->L^2^2).
          galois_rep_adic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl)
          rw /\
          (!(q:num).
               prime q /\ ~(q IN Smin) /\ (!(j:num). j < ni ==> ~(q = qi j))
               ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group l)
                   rw
                   q) /\
          (!(f:A->A).
               f IN
               group_carrier (galois_group (subfield_generated qb {},qb) I)
               ==> ring_matrix_map pl (rw f) = r f) /\
          galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl)
          rw
          p /\
          galois_rep_flat_at (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl)
          rw
          p /\
          (!(q:num).
               q IN Smin /\ ~(q = p)
               ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb)
                   I
                   l
                   rw
                   q)
          ==> (?(x:T->L).
                   ring_homomorphism (ThI 0,l) x /\
                   (!(c:L). c IN ring_carrier l ==> x (hTI 0 c) = c) /\
                   (!(f:A->A).
                        f IN
                        group_carrier
                        (galois_group (subfield_generated qb {},qb) I)
                        ==> 
                        ring_matrix_trace l (ring_matrix_map x (rT 0 f)) =
                        ring_matrix_trace l (rw f)))`;;

(* ------------------------------------------------------------------------- *)
(* One chain of insert rungs, then the rung at p at its top: ordinary        *)
(* at p.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ml_rt_top_ord_text =
  ml_rt_chain_texts_term ml_rt_chain_texts_ants
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
     (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
     (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
     (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (qi:num->num)
     (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
     (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
     (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
     (imI:num->X->X) (jmI:num->X->X) (dlI:num->T) (Tho:T ring) (hTo:L->T)
     (pTo:T->K) (rTo:(A->A)->T^2^2) (Fro:(A->A)->bool) (piTo:T->L)
     (Moo:X group) (eTo:T->X->X) (Bo:X->X->L) (Mf:X group) (eTf:T->X->X)
     (Bf:X->X->L) (im:X->X) (jm:X->X) (dl:T) (P0:L^2^2) (alpha:L) (sg:A->A). T`
   ((1--40) @ [63] @ (41--62) @ (64--118))
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
     (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (Tho:T ring) (hTo:L->T)
     (rTo:(A->A)->T^2^2).
      !(rw:(A->A)->L^2^2).
          galois_rep_adic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl)
          rw /\
          (!(q:num).
               prime q /\ ~(q IN Smin) /\ (!(j:num). j < ni ==> ~(q = qi j))
               ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group l)
                   rw
                   q) /\
          (!(f:A->A).
               f IN
               group_carrier (galois_group (subfield_generated qb {},qb) I)
               ==> ring_matrix_map pl (rw f) = r f) /\
          galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl)
          rw
          p /\
          galois_rep_ordinary_at (subfield_generated qb {},qb) I l rw p /\
          (!(q:num).
               q IN Smin /\ ~(q = p)
               ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb)
                   I
                   l
                   rw
                   q)
          ==> (?(x:T->L).
                   ring_homomorphism (Tho,l) x /\
                   (!(c:L). c IN ring_carrier l ==> x (hTo c) = c) /\
                   (!(f:A->A).
                        f IN
                        group_carrier
                        (galois_group (subfield_generated qb {},qb) I)
                        ==> 
                        ring_matrix_trace l (ring_matrix_map x (rTo f)) =
                        ring_matrix_trace l (rw f)))`;;

the_interface := ml_rt_chain_texts_saved_interface;;
type_invention_error := ml_rt_chain_texts_saved_tie;;
