(* ========================================================================= *)
(* The statements of three R = T theorems on universal deformation rings for *)
(* a ladder with two kinds of rungs, as terms: a chain of insert rungs and   *)
(* above it a chain of rungs with a line.                                    *)
(*                                                                           *)
(*   ml_rt_top2_flat_text     flat at p                                      *)
(*   ml_rt_top2_ord_text      ordinary at p: the rung at p on the top of the *)
(*                            line chain                                     *)
(*   ml_rt_top2_strict_text   strictly ordinary at p, with the rank clause   *)
(*                            of the insert rungs as an inequality           *)
(*                                                                           *)
(* Each is a closed term  !variables. A1 /\ .. /\ An ==> C.  The first has   *)
(* the antecedents of ml_rt_top_flat_text (FLT/ml_rt_chain_texts.ml), then   *)
(* the chain of the line primes tl with the residual values zl, the residual *)
(* line at each, the junction of the two chains and the line rungs. The      *)
(* second has these and the ordinary level with the rung at p on the top of  *)
(* the line chain. The third is the first for the strictly ordinary          *)
(* condition at p with its character chi: seven antecedents take the place   *)
(* of six. C: the top module has a finite basis over the top Hecke ring, and *)
(* every lift rw of r to l of the top type has an l-algebra map x from the   *)
(* top Hecke ring to l with tr (x (rL 0 f)) = tr (rw f) for every f. The     *)
(* three terms are the conclusions of the theorems ML_RT_TOP2_FLAT, ML_RT_   *)
(* TOP2_ORD and ML_RT_TOP2_STRICT, with the names and the types of their     *)
(* variables.                                                                *)
(*                                                                           *)
(* The file holds terms only: no theorem and no definition. Its list of      *)
(* antecedents continues the list of FLT/ml_rt_chain_texts.ml, and its       *)
(* terms are joined by the function of that file. Every quotation is closed, *)
(* as there. The file needs that file and the files that define the          *)
(* constants of its own quotations.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_texts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_texts.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_type2.ml";;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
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
needs "FLT/ordinary.ml";;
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
type_invention_error := ml_rt_chain2_texts_saved_tie;;

let ml_rt_chain2_texts_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The further antecedents, numbered on from those of the list               *)
(* ml_rt_chain_texts_ants (which come first in this list): \ its free        *)
(* variables with their types. the antecedent.                               *)
(* ------------------------------------------------------------------------- *)

let ml_rt_chain2_texts_ants =
  ml_rt_chain_texts_ants @ map (snd o strip_abs)
 [(* 119 *)
  `\(Smin:num->bool) (p:num) (ni:num) (qi:num->num) (nl:num) (tl:num->num).
     !(j:num).
         j < nl
         ==> prime (tl j) /\
             ~(tl j = p) /\
             ~(tl j IN Smin) /\
             (!(i:num). i < ni ==> ~(tl j = qi i))`;
  (* 120 *)
  `\(nl:num) (tl:num->num).
     !(i:num) (j:num). i < j /\ j < nl ==> ~(tl i = tl j)`;
  (* 121 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (nl:num) (tl:num->num)
    (zl:num->K).
     !(j:num).
         j < nl
         ==> zl j IN ring_carrier k /\
             ml_galois_rep_line_at (subfield_generated qb {},qb) I k r
             (tl j)
             (zl j)`;
  (* 122 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (M:num->A->bool) (nl:num)
    (tl:num->num) (zl:num->K).
     !(j:num).
         j < nl
         ==> (!(f:A->A).
                  f IN
                  group_carrier
                  (decomposition_group (subfield_generated qb {},qb) I
                  (M (tl j) INTER ring_carrier (ring_of_integers qb))) /\
                  (!(x:A).
                       x IN ring_carrier (ring_of_integers qb)
                       ==> 
                       ring_sub qb (f x) (ring_pow qb x (tl j)) IN
                       M (tl j))
                  ==> ~(ring_matrix_det k (r f) = ring_mul k (zl j) (zl j)))`;
  (* 123 *)
  `\(ThI:num->T ring) (nl:num) (sJ:T->Z) (ThL:num->Z ring).
     ring_isomorphism (ThI 0,ThL nl) sJ`;
  (* 124 *)
  `\(l:L ring) (hTI:num->L->T) (nl:num) (sJ:T->Z) (hTL:num->L->Z).
     !(c:L). c IN ring_carrier l ==> hTL nl c = sJ (hTI 0 c)`;
  (* 125 *)
  `\(ThI:num->T ring) (pTI:num->T->K) (nl:num) (sJ:T->Z) (pTL:num->Z->K).
     !(a:T). a IN ring_carrier (ThI 0) ==> pTL nl (sJ a) = pTI 0 a`;
  (* 126 *)
  `\(qb:A ring) (rT:num->(A->A)->T^2^2) (nl:num) (sJ:T->Z)
    (rL:num->(A->A)->Z^2^2).
     !(f:A->A).
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> rL nl f = ring_matrix_map sJ (rT 0 f)`;
  (* 127 *)
  `\(MoI:num->X group) (nl:num) (MoL:num->X group). MoL nl = MoI 0`;
  (* 128 *)
  `\(ThI:num->T ring) (MoI:num->X group) (eTI:num->T->X->X) (nl:num)
    (sJ:T->Z) (eTL:num->Z->X->X).
     !(a:T) (x:X).
         a IN ring_carrier (ThI 0) /\ x IN group_carrier (MoI 0)
         ==> eTL nl (sJ a) x = eTI 0 a x`;
  (* 129 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
    (M:num->A->bool) (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (nl:num)
    (tl:num->num) (zl:num->K) (ThL:num->Z ring) (hTL:num->L->Z)
    (pTL:num->Z->K) (rL:num->(A->A)->Z^2^2) (FrL:num->(A->A)->bool)
    (piTL:num->Z->L) (MoL:num->X group) (eTL:num->Z->X->X) (BL:num->X->X->L)
    (ioL:num->X->X) (joL:num->X->X) (dlL:num->Z) (alL:num->L).
     !(jx:num).
         jx < nl
         ==> residue_map (ThL jx,k) (pTL jx) /\
             ring_homomorphism (l,ThL jx) (hTL jx) /\
             (!(c:L). c IN ring_carrier l ==> pTL jx (hTL jx c) = pl c) /\
             noetherian_ring (ThL jx) /\
             adically_complete (ThL jx) (ring_kernel (ThL jx,k) (pTL jx)) /\
             (?(b:Z->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThL jx),
                   (\(c:L) (t:Z). ring_mul (ThL jx) (hTL jx c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). j < ni ==> ~(q = qi j)) /\
                  (!(j:num). jx <= j /\ j < nl ==> ~(q = tl j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThL jx))
                      (rL jx)
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTL jx) (rL jx f) = r f) /\
             galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
             (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx)
             p /\
             galois_rep_flat_at (subfield_generated qb {},qb) I (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx)
             p /\
             (!(q:num).
                  q IN Smin /\ ~(q = p)
                  ==> galois_rep_unipotent_on_inertia_at
                      (subfield_generated qb {},qb)
                      I
                      (ThL jx)
                      (rL jx)
                      q) /\
             (!(j:num).
                  jx <= j /\ j < nl
                  ==> (?(z:Z).
                         z IN ring_carrier (ThL jx) /\
                         pTL jx z = zl j /\
                         ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I
                         (ThL jx)
                         (rL jx)
                         (tl j)
                         z)) /\
             ring_homomorphism (ThL jx,l) (piTL jx) /\
             (!(c:L). c IN ring_carrier l ==> piTL jx (hTL jx c) = c) /\
             (!(t:Z).
                  t IN ring_carrier (ThL jx) ==> pl
                      (piTL jx t) = pTL jx t) /\
             ~(IMAGE (piTL jx)
               {a | a IN ring_carrier (ThL jx) /\
                    (!(b:Z).
                         b IN ring_kernel (ThL jx,l) (piTL jx)
                         ==> 
                         ring_mul (ThL jx) a b = ring_0 (ThL jx))} =
               {ring_0 l}) /\
             module (ThL jx) (MoL jx,eTL jx) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoL jx)
                  ==> module_homomorphism l
                      ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                       ring_module l)
                      (BL jx x)) /\
             (!(y:X).
                  y IN group_carrier (MoL jx)
                  ==> module_homomorphism l
                      ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                       ring_module l)
                      (\(x:X). BL jx x y)) /\
             (!(a:Z) (x:X) (y:X).
                  a IN ring_carrier (ThL jx) /\
                  x IN group_carrier (MoL jx) /\
                  y IN group_carrier (MoL jx)
                  ==> BL jx (eTL jx a x) y = BL jx x (eTL jx a y)) /\
             (!(x:X).
                  x IN group_carrier (MoL jx) /\
                  (!(y:X).
                       y IN group_carrier (MoL jx) ==> BL jx x y = ring_0 l)
                  ==> x = group_id (MoL jx)) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoL jx) /\
                         (!(y:X).
                         y IN group_carrier
                           (MoL jx) ==> BL jx x y = h y))) /\
             FrL jx SUBSET
             group_carrier (galois_group (subfield_generated qb {},qb) I) /\
             ring_carrier
             (subring_generated (ThL jx)
             (IMAGE (hTL jx) (ring_carrier l) UNION
              {ring_add (ThL jx) (rL jx g$1$1) (rL jx g$2$2) | g | 
              g IN
              FrL jx})) =
             ring_carrier (ThL jx) /\
             ~({x | x IN group_carrier (MoL jx) /\
                    (!(a:Z).
                         a IN ring_kernel (ThL jx,l) (piTL jx)
                         ==> 
                         eTL jx a x = group_id (MoL jx))} =
               {group_id (MoL jx)}) /\
             module_dimension l (MoL jx,(\(c:L) (x:X). eTL jx
                 (hTL jx c) x)) <=
             module_dimension l
             (subgroup_generated (MoL jx)
              {x | x IN group_carrier (MoL jx) /\
                   (!(a:Z).
                        a IN ring_kernel (ThL jx,l) (piTL jx)
                        ==> 
                        eTL jx a x = group_id (MoL jx))},
              (\(c:L) (x:X). eTL jx (hTL jx c) x)) *
             module_dimension l
             (ring_additive_group (ThL jx),
              (\(c:L) (t:Z). ring_mul (ThL jx) (hTL jx c) t)) /\
             residue_map (ThL (SUC jx),k) (pTL (SUC jx)) /\
             ring_homomorphism (l,ThL (SUC jx)) (hTL (SUC jx)) /\
             (!(c:L).
                  c IN ring_carrier l
                  ==> pTL (SUC jx) (hTL (SUC jx) c) = pl c) /\
             noetherian_ring (ThL (SUC jx)) /\
             adically_complete (ThL (SUC jx))
             (ring_kernel (ThL (SUC jx),k) (pTL (SUC jx))) /\
             (?(b:Z->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThL (SUC jx)),
                   (\(c:L) (t:Z).
                        ring_mul (ThL (SUC jx)) (hTL (SUC jx) c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThL (SUC jx))
             (ring_kernel (ThL (SUC jx),k) (pTL (SUC jx)))
             (rL (SUC jx)) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). j < ni ==> ~(q = qi j)) /\
                  (!(j:num). SUC jx <= j /\ j < nl ==> ~(q = tl j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThL (SUC jx)))
                      (rL (SUC jx))
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTL (SUC jx)) (rL
                      (SUC jx) f) = r f) /\
             ring_homomorphism (ThL (SUC jx),l) (piTL (SUC jx)) /\
             (!(c:L).
                  c IN ring_carrier l ==> piTL (SUC jx) (hTL
                      (SUC jx) c) = c) /\
             (!(t:Z).
                  t IN ring_carrier (ThL (SUC jx))
                  ==> pl (piTL (SUC jx) t) = pTL (SUC jx) t) /\
             ~(IMAGE (piTL (SUC jx))
               {a | a IN ring_carrier (ThL (SUC jx)) /\
                    (!(b:Z).
                         b IN ring_kernel (ThL (SUC jx),l) (piTL (SUC jx))
                         ==> 
                         ring_mul (ThL (SUC jx)) a b =
                         ring_0 (ThL (SUC jx)))} =
               {ring_0 l}) /\
             module (ThL (SUC jx)) (MoL (SUC jx),eTL (SUC jx)) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoL (SUC jx),
                   (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx))
                  ==> module_homomorphism l
                      ((MoL (SUC jx),
                        (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                       ring_module l)
                      (BL (SUC jx) x)) /\
             (!(y:X).
                  y IN group_carrier (MoL (SUC jx))
                  ==> module_homomorphism l
                      ((MoL (SUC jx),
                        (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                       ring_module l)
                      (\(x:X). BL (SUC jx) x y)) /\
             (!(a:Z) (x:X) (y:X).
                  a IN ring_carrier (ThL (SUC jx)) /\
                  x IN group_carrier (MoL (SUC jx)) /\
                  y IN group_carrier (MoL (SUC jx))
                  ==> BL (SUC jx) (eTL (SUC jx) a x) y =
                      BL (SUC jx) x (eTL (SUC jx) a y)) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx)) /\
                  (!(y:X).
                       y IN group_carrier (MoL (SUC jx))
                       ==> 
                       BL (SUC jx) x y = ring_0 l)
                  ==> x = group_id (MoL (SUC jx))) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoL (SUC jx),
                    (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoL (SUC jx)) /\
                         (!(y:X).
                         y IN group_carrier (MoL (SUC jx))
                         ==> 
                         BL (SUC jx) x y = h y))) /\
             alL jx IN ring_carrier l /\
             pl (alL jx) = zl jx /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (decomposition_group (subfield_generated qb {},qb) I
                  (M (tl jx) INTER ring_carrier (ring_of_integers qb))) /\
                  (!(x:A).
                       x IN ring_carrier (ring_of_integers qb)
                       ==> 
                       ring_sub qb (f x) (ring_pow qb x (tl jx)) IN
                       M (tl jx))
                  ==> ring_add l
                      (ring_sub l (ring_pow l (alL jx) 2)
                      (ring_mul l
                       (ring_matrix_trace l
                       (ring_matrix_map (piTL (SUC jx)) (rL (SUC jx) f)))
                      (alL jx)))
                      (ring_of_num l (tl jx)) =
                      ring_0 l) /\
             ~(ring_sub l (ring_pow l (alL jx) 2) (ring_1 l) = ring_0 l) /\
             module_homomorphism l
             ((MoL (SUC jx),(\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
              MoL jx,
              (\(c:L) (x:X). eTL jx (hTL jx c) x))
             (ioL jx) /\
             module_homomorphism l
             ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
              MoL (SUC jx),
              (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x))
             (joL jx) /\
             (!(y:X) (x:X).
                  y IN group_carrier (MoL jx) /\
                  x IN group_carrier (MoL (SUC jx))
                  ==> BL (SUC jx) (joL jx y) x = BL jx y (ioL jx x)) /\
             dlL jx IN ring_carrier (ThL (SUC jx)) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx))
                  ==> joL jx (ioL jx x) = eTL (SUC jx) (dlL jx) x) /\
             ideal_generated l {piTL (SUC jx) (dlL jx)} =
             ideal_generated l
             {ring_sub l (ring_pow l (alL jx) 2) (ring_1 l)} /\
             IMAGE (ioL jx)
             {x | x IN group_carrier (MoL (SUC jx)) /\
                  (!(a:Z).
                       a IN ring_kernel (ThL (SUC jx),l) (piTL (SUC jx))
                       ==> 
                       eTL (SUC jx) a x = group_id (MoL (SUC jx)))} =
             {x | x IN group_carrier (MoL jx) /\
                  (!(a:Z).
                       a IN ring_kernel (ThL jx,l) (piTL jx)
                       ==> 
                       eTL jx a x = group_id (MoL jx))} /\
             (!(g:A->A).
                  g IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_trace l
                      (ring_matrix_map (piTL jx) (rL jx g)) =
                      ring_matrix_trace l
                      (ring_matrix_map (piTL (SUC jx)) (rL (SUC jx) g)))`;
  (* 130 *)
  `\(l:L ring) (ThL:num->Z ring) (piTL:num->Z->L).
     ring_homomorphism (ThL 0,l) (piTL 0)`;
  (* 131 *)
  `\(l:L ring) (hTL:num->L->Z) (piTL:num->Z->L).
     !(c:L). c IN ring_carrier l ==> piTL 0 (hTL 0 c) = c`;
  (* 132 *)
  `\(pl:L->K) (ThL:num->Z ring) (pTL:num->Z->K) (piTL:num->Z->L).
     !(t:Z). t IN ring_carrier (ThL 0) ==> pl (piTL 0 t) = pTL 0 t`;
  (* 133 *)
  `\(l:L ring) (ThL:num->Z ring) (piTL:num->Z->L).
     ~(IMAGE (piTL 0)
       {a | a IN ring_carrier (ThL 0) /\
            (!(b:Z).
                 b IN ring_kernel (ThL 0,l) (piTL 0)
                 ==> ring_mul (ThL 0) a b = ring_0 (ThL 0))} =
       {ring_0 l})`;
  (* 134 *)
  `\(k:K ring) (Tho:Z ring) (pTo:Z->K). residue_map (Tho,k) pTo`;
  (* 135 *)
  `\(l:L ring) (Tho:Z ring) (hTo:L->Z). ring_homomorphism (l,Tho) hTo`;
  (* 136 *)
  `\(l:L ring) (pl:L->K) (hTo:L->Z) (pTo:Z->K).
     !(c:L). c IN ring_carrier l ==> pTo (hTo c) = pl c`;
  (* 137 *)
  `\(Tho:Z ring). noetherian_ring Tho`;
  (* 138 *)
  `\(k:K ring) (Tho:Z ring) (pTo:Z->K).
     adically_complete Tho (ring_kernel (Tho,k) pTo)`;
  (* 139 *)
  `\(l:L ring) (Tho:Z ring) (hTo:L->Z).
     ?(b:Z->bool).
         FINITE b /\
         module_basis l
         (ring_additive_group Tho,(\(c:L) (t:Z). ring_mul Tho (hTo c) t))
         b`;
  (* 140 *)
  `\(qb:A ring) (k:K ring) (Tho:Z ring) (pTo:Z->K) (rTo:(A->A)->Z^2^2).
     galois_rep_adic (subfield_generated qb {},qb) I Tho
     (ring_kernel (Tho,k) pTo)
     rTo`;
  (* 141 *)
  `\(qb:A ring) (Smin:num->bool) (ni:num) (qi:num->num) (nl:num)
    (tl:num->num) (Tho:Z ring) (rTo:(A->A)->Z^2^2).
     !(q:num).
         prime q /\
         ~(q IN Smin) /\
         (!(j:num). j < ni ==> ~(q = qi j)) /\
         (!(j:num). 0 <= j /\ j < nl ==> ~(q = tl j))
         ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group Tho)
             rTo
             q`;
  (* 142 *)
  `\(qb:A ring) (r:(A->A)->K^2^2) (pTo:Z->K) (rTo:(A->A)->Z^2^2).
     !(f:A->A).
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_map pTo (rTo f) = r f`;
  (* 143 *)
  `\(qb:A ring) (k:K ring) (p:num) (Tho:Z ring) (pTo:Z->K)
    (rTo:(A->A)->Z^2^2).
     galois_rep_det_cyclotomic (subfield_generated qb {},qb) I Tho
     (ring_kernel (Tho,k) pTo)
     rTo
     p`;
  (* 144 *)
  `\(qb:A ring) (p:num) (Tho:Z ring) (rTo:(A->A)->Z^2^2).
     galois_rep_ordinary_at (subfield_generated qb {},qb) I Tho rTo p`;
  (* 145 *)
  `\(qb:A ring) (Smin:num->bool) (p:num) (Tho:Z ring) (rTo:(A->A)->Z^2^2).
     !(q:num).
         q IN Smin /\ ~(q = p)
         ==> galois_rep_unipotent_on_inertia_at
             (subfield_generated qb {},qb)
             I
             Tho
             rTo
             q`;
  (* 146 *)
  `\(qb:A ring) (nl:num) (tl:num->num) (zl:num->K) (Tho:Z ring) (pTo:Z->K)
    (rTo:(A->A)->Z^2^2).
     !(j:num).
         0 <= j /\ j < nl
         ==> (?(z:Z).
                  z IN ring_carrier Tho /\
                  pTo z = zl j /\
                  ml_galois_rep_line_at (subfield_generated qb {},qb) I Tho
                  rTo
                  (tl j)
                  z)`;
  (* 147 *)
  `\(l:L ring) (Tho:Z ring) (piTo:Z->L). ring_homomorphism (Tho,l) piTo`;
  (* 148 *)
  `\(l:L ring) (hTo:L->Z) (piTo:Z->L).
     !(c:L). c IN ring_carrier l ==> piTo (hTo c) = c`;
  (* 149 *)
  `\(pl:L->K) (Tho:Z ring) (pTo:Z->K) (piTo:Z->L).
     !(t:Z). t IN ring_carrier Tho ==> pl (piTo t) = pTo t`;
  (* 150 *)
  `\(l:L ring) (Tho:Z ring) (piTo:Z->L).
     ~(IMAGE piTo
       {a | a IN ring_carrier Tho /\
            (!(b:Z).
                 b IN ring_kernel (Tho,l) piTo
                 ==> ring_mul Tho a b = ring_0 Tho)} =
       {ring_0 l})`;
  (* 151 *)
  `\(Moo:X group) (Tho:Z ring) (eTo:Z->X->X). module Tho (Moo,eTo)`;
  (* 152 *)
  `\(l:L ring) (Moo:X group) (hTo:L->Z) (eTo:Z->X->X).
     ?(b:X->bool).
         FINITE b /\ module_basis l (Moo,(\(c:L) (x:X). eTo (hTo c) x)) b`;
  (* 153 *)
  `\(l:L ring) (Moo:X group) (Bo:X->X->L) (hTo:L->Z) (eTo:Z->X->X).
     !(x:X).
         x IN group_carrier Moo
         ==> module_homomorphism l
             ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
             (Bo x)`;
  (* 154 *)
  `\(l:L ring) (Moo:X group) (Bo:X->X->L) (hTo:L->Z) (eTo:Z->X->X).
     !(y:X).
         y IN group_carrier Moo
         ==> module_homomorphism l
             ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
             (\(x:X). Bo x y)`;
  (* 155 *)
  `\(Moo:X group) (Bo:X->X->L) (Tho:Z ring) (eTo:Z->X->X).
     !(a:Z) (x:X) (y:X).
         a IN ring_carrier Tho /\
         x IN group_carrier Moo /\
         y IN group_carrier Moo
         ==> Bo (eTo a x) y = Bo x (eTo a y)`;
  (* 156 *)
  `\(l:L ring) (Moo:X group) (Bo:X->X->L) (hTo:L->Z) (eTo:Z->X->X).
     !(h:X->L).
         module_homomorphism l
         ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),ring_module l)
         h
         ==> (?(x:X).
                  x IN group_carrier Moo /\
                  (!(y:X). y IN group_carrier Moo ==> Bo x y = h y))`;
  (* 157 *)
  `\(l:L ring) (Fro:(A->A)->bool) (Tho:Z ring) (hTo:L->Z)
    (rTo:(A->A)->Z^2^2).
     ring_carrier
     (subring_generated Tho
     (IMAGE hTo (ring_carrier l) UNION
      {ring_add Tho (rTo g$1$1) (rTo g$2$2) | 
      g IN Fro})) =
     ring_carrier Tho`;
  (* 158 *)
  `\(l:L ring) (Moo:X group) (Tho:Z ring) (piTo:Z->L) (eTo:Z->X->X).
     ~({x | x IN group_carrier Moo /\
            (!(a:Z).
                 a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)} =
       {group_id Moo})`;
  (* 159 *)
  `\(l:L ring) (Moo:X group) (Tho:Z ring) (hTo:L->Z) (piTo:Z->L)
    (eTo:Z->X->X).
     module_dimension l (Moo,(\(c:L) (x:X). eTo (hTo c) x)) =
     module_dimension l
     (subgroup_generated Moo
      {x | x IN group_carrier Moo /\
           (!(a:Z).
                a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)},
      (\(c:L) (x:X). eTo (hTo c) x)) *
     module_dimension l
     (ring_additive_group Tho,(\(c:L) (t:Z). ring_mul Tho (hTo c) t))`;
  (* 160 *)
  `\(ThL:num->Z ring) (MoL:num->X group) (eTL:num->Z->X->X).
     module (ThL 0) (MoL 0,eTL 0)`;
  (* 161 *)
  `\(l:L ring) (hTL:num->L->Z) (MoL:num->X group) (eTL:num->Z->X->X).
     ?(b:X->bool).
         FINITE b /\
         module_basis l (MoL 0,(\(c:L) (x:X). eTL 0 (hTL 0 c) x)) b`;
  (* 162 *)
  `\(l:L ring) (hTL:num->L->Z) (MoL:num->X group) (eTL:num->Z->X->X)
    (BL:num->X->X->L).
     !(x:X).
         x IN group_carrier (MoL 0)
         ==> module_homomorphism l
             ((MoL 0,(\(c:L) (x:X). eTL 0 (hTL 0 c) x)),ring_module l)
             (BL 0 x)`;
  (* 163 *)
  `\(l:L ring) (hTL:num->L->Z) (MoL:num->X group) (eTL:num->Z->X->X)
    (BL:num->X->X->L).
     !(y:X).
         y IN group_carrier (MoL 0)
         ==> module_homomorphism l
             ((MoL 0,(\(c:L) (x:X). eTL 0 (hTL 0 c) x)),ring_module l)
             (\(x:X). BL 0 x y)`;
  (* 164 *)
  `\(ThL:num->Z ring) (MoL:num->X group) (eTL:num->Z->X->X)
    (BL:num->X->X->L).
     !(a:Z) (x:X) (y:X).
         a IN ring_carrier (ThL 0) /\
         x IN group_carrier (MoL 0) /\
         y IN group_carrier (MoL 0)
         ==> BL 0 (eTL 0 a x) y = BL 0 x (eTL 0 a y)`;
  (* 165 *)
  `\(l:L ring) (MoL:num->X group) (BL:num->X->X->L).
     !(x:X).
         x IN group_carrier (MoL 0) /\
         (!(y:X). y IN group_carrier (MoL 0) ==> BL 0 x y = ring_0 l)
         ==> x = group_id (MoL 0)`;
  (* 166 *)
  `\(l:L ring) (hTL:num->L->Z) (MoL:num->X group) (eTL:num->Z->X->X)
    (BL:num->X->X->L).
     !(h:X->L).
         module_homomorphism l
         ((MoL 0,(\(c:L) (x:X). eTL 0 (hTL 0 c) x)),ring_module l)
         h
         ==> (?(x:X).
                  x IN group_carrier (MoL 0) /\
                  (!(y:X). y IN group_carrier (MoL 0) ==> BL 0 x y = h y))`;
  (* 167 *)
  `\(l:L ring) (Moo:X group) (im:X->X) (hTL:num->L->Z) (MoL:num->X group)
    (eTL:num->Z->X->X) (hTo:L->Z) (eTo:Z->X->X).
     module_homomorphism l
     ((MoL 0,(\(c:L) (x:X). eTL 0 (hTL 0 c) x)),
      Moo,
      (\(c:L) (x:X). eTo (hTo c) x))
     im`;
  (* 168 *)
  `\(l:L ring) (Moo:X group) (jm:X->X) (hTL:num->L->Z) (MoL:num->X group)
    (eTL:num->Z->X->X) (hTo:L->Z) (eTo:Z->X->X).
     module_homomorphism l
     ((Moo,(\(c:L) (x:X). eTo (hTo c) x)),
      MoL 0,
      (\(c:L) (x:X). eTL 0 (hTL 0 c) x))
     jm`;
  (* 169 *)
  `\(Moo:X group) (Bo:X->X->L) (im:X->X) (jm:X->X) (MoL:num->X group)
    (BL:num->X->X->L).
     !(y:X) (x:X).
         y IN group_carrier Moo /\ x IN group_carrier (MoL 0)
         ==> BL 0 (jm y) x = Bo y (im x)`;
  (* 170 *)
  `\(ThL:num->Z ring) (dl:Z). dl IN ring_carrier (ThL 0)`;
  (* 171 *)
  `\(im:X->X) (jm:X->X) (MoL:num->X group) (eTL:num->Z->X->X) (dl:Z).
     !(x:X). x IN group_carrier (MoL 0) ==> jm (im x) = eTL 0 dl x`;
  (* 172 *)
  `\(l:L ring) (alpha:L) (piTL:num->Z->L) (dl:Z).
     ideal_generated l {piTL 0 dl} =
     ideal_generated l {ring_sub l (ring_pow l alpha 2) (ring_1 l)}`;
  (* 173 *)
  `\(l:L ring) (Moo:X group) (im:X->X) (ThL:num->Z ring) (piTL:num->Z->L)
    (MoL:num->X group) (eTL:num->Z->X->X) (Tho:Z ring) (piTo:Z->L)
    (eTo:Z->X->X).
     IMAGE im
     {x | x IN group_carrier (MoL 0) /\
          (!(a:Z).
               a IN ring_kernel (ThL 0,l) (piTL 0)
               ==> eTL 0 a x = group_id (MoL 0))} =
     {x | x IN group_carrier Moo /\
          (!(a:Z). a IN ring_kernel (Tho,l) piTo ==> eTo a x = group_id Moo)}`;
  (* 174 *)
  `\(qb:A ring) (l:L ring) (rL:num->(A->A)->Z^2^2) (piTL:num->Z->L)
    (rTo:(A->A)->Z^2^2) (piTo:Z->L).
     !(g:A->A).
         g IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_trace l (ring_matrix_map piTo (rTo g)) =
             ring_matrix_trace l (ring_matrix_map (piTL 0) (rL 0 g))`;
  (* 175 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (l:L ring) (P0:L^2^2)
    (rTo:(A->A)->Z^2^2) (piTo:Z->L).
     !(g:A->A).
         g IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M p INTER ring_carrier (ring_of_integers qb)))
         ==> ring_matrix_vector_mul l (ring_matrix_map piTo (rTo g))
             (lambda (i:num). P0$i$1) IN
             ring_vector_line l (lambda (i:num). P0$i$1)`;
  (* 176 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (l:L ring) (P0:L^2^2)
    (rTo:(A->A)->Z^2^2) (piTo:Z->L).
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
  (* 177 *)
  `\(l:L ring) (P0:L^2^2) (alpha:L) (sg:A->A) (rTo:(A->A)->Z^2^2)
    (piTo:Z->L).
     !(x:L^2).
         ring_vector l x
         ==> ((lambda (i:num).
                   ring_sub l
                   (ring_matrix_vector_mul l (ring_matrix_map piTo (rTo sg))
                    x$
                    i)
                   (ring_mul l alpha (x$i))):L^2) IN
             ring_vector_line l ((lambda (i:num). P0$i$1):L^2)`;
  (* 178 *)
  `\(qb:A ring) (k:K ring) (p:num) (M:num->A->bool) (l:L ring) (pl:L->K)
    (chi:(A->A)->L).
     !(g:A->A).
         g IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M p INTER ring_carrier (ring_of_integers qb)))
         ==> chi g IN ring_carrier l /\
             pl (chi g) = ring_of_int k (cyclotomic_character qb p g)`;
  (* 179 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (p:num) (Vq:num->A->bool)
    (M:num->A->bool) (pl:L->K) (chi:(A->A)->L).
     strict_ordinary_condition
     (group_carrier
     (decomposition_group (subfield_generated qb {},qb) I
     (M p INTER ring_carrier (ring_of_integers qb))))
     (group_carrier
     (inertia_group (subfield_generated qb {},qb) I
      (subring_generated qb (Vq p))
     (M p)))
     chi
     (k,pl,I)
     (matrix_action k r)`;
  (* 180 *)
  `\(qb:A ring) (p:num) (M:num->A->bool) (l:L ring) (chi:(A->A)->L).
     !(f:A->A) (e:num) (c:num).
         f IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M p INTER ring_carrier (ring_of_integers qb))) /\
         (!(z:A).
              z IN ring_carrier qb /\ ring_pow qb z (p EXP e) = ring_1 qb
              ==> f z = ring_pow qb z c)
         ==> ring_sub l (chi f) (ring_of_num l c) IN
             ideal_generated l {ring_of_num l (p EXP e)}`;
  (* 181 *)
  `\(qb:A ring) (k:K ring) (p:num) (ni:num) (ThI:num->T ring)
    (pTI:num->T->K) (rT:num->(A->A)->T^2^2).
     galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I (ThI ni)
     (ring_kernel (ThI ni,k) (pTI ni))
     (rT ni)
     p`;
  (* 182 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
    (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
    (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
    (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (ThI:num->T ring)
    (hTI:num->L->T) (pTI:num->T->K) (rT:num->(A->A)->T^2^2)
    (MoI:num->X group) (eTI:num->T->X->X) (chi:(A->A)->L).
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
                        strict_ordinary_condition
                        (group_carrier
                        (decomposition_group (subfield_generated qb {},qb) I
                        (M v INTER ring_carrier (ring_of_integers qb))))
                        (group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                        (M v)))
                        chi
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
                         strict_ordinary_condition
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb))))
                         (group_carrier
                         (
                         inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                         (M v)))
                         chi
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
                         strict_ordinary_condition
                         (group_carrier
                         (
                         decomposition_group (subfield_generated qb {},qb)
                         I
                         (M v INTER ring_carrier (ring_of_integers qb))))
                         (group_carrier
                         (
                         inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb (Vq v))
                         (M v)))
                         chi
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
  (* 183 *)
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
             galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I
             (ThI kk)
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
                 (hTI kk c) x)) <=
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
  (* 184 *)
  `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
    (M:num->A->bool) (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (nl:num)
    (tl:num->num) (zl:num->K) (ThL:num->Z ring) (hTL:num->L->Z)
    (pTL:num->Z->K) (rL:num->(A->A)->Z^2^2) (FrL:num->(A->A)->bool)
    (piTL:num->Z->L) (MoL:num->X group) (eTL:num->Z->X->X) (BL:num->X->X->L)
    (ioL:num->X->X) (joL:num->X->X) (dlL:num->Z) (alL:num->L).
     !(jx:num).
         jx < nl
         ==> residue_map (ThL jx,k) (pTL jx) /\
             ring_homomorphism (l,ThL jx) (hTL jx) /\
             (!(c:L). c IN ring_carrier l ==> pTL jx (hTL jx c) = pl c) /\
             noetherian_ring (ThL jx) /\
             adically_complete (ThL jx) (ring_kernel (ThL jx,k) (pTL jx)) /\
             (?(b:Z->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThL jx),
                   (\(c:L) (t:Z). ring_mul (ThL jx) (hTL jx c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). j < ni ==> ~(q = qi j)) /\
                  (!(j:num). jx <= j /\ j < nl ==> ~(q = tl j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThL jx))
                      (rL jx)
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTL jx) (rL jx f) = r f) /\
             galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
             (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx)
             p /\
             galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I
             (ThL jx)
             (ring_kernel (ThL jx,k) (pTL jx))
             (rL jx)
             p /\
             (!(q:num).
                  q IN Smin /\ ~(q = p)
                  ==> galois_rep_unipotent_on_inertia_at
                      (subfield_generated qb {},qb)
                      I
                      (ThL jx)
                      (rL jx)
                      q) /\
             (!(j:num).
                  jx <= j /\ j < nl
                  ==> (?(z:Z).
                         z IN ring_carrier (ThL jx) /\
                         pTL jx z = zl j /\
                         ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I
                         (ThL jx)
                         (rL jx)
                         (tl j)
                         z)) /\
             ring_homomorphism (ThL jx,l) (piTL jx) /\
             (!(c:L). c IN ring_carrier l ==> piTL jx (hTL jx c) = c) /\
             (!(t:Z).
                  t IN ring_carrier (ThL jx) ==> pl
                      (piTL jx t) = pTL jx t) /\
             ~(IMAGE (piTL jx)
               {a | a IN ring_carrier (ThL jx) /\
                    (!(b:Z).
                         b IN ring_kernel (ThL jx,l) (piTL jx)
                         ==> 
                         ring_mul (ThL jx) a b = ring_0 (ThL jx))} =
               {ring_0 l}) /\
             module (ThL jx) (MoL jx,eTL jx) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoL jx)
                  ==> module_homomorphism l
                      ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                       ring_module l)
                      (BL jx x)) /\
             (!(y:X).
                  y IN group_carrier (MoL jx)
                  ==> module_homomorphism l
                      ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                       ring_module l)
                      (\(x:X). BL jx x y)) /\
             (!(a:Z) (x:X) (y:X).
                  a IN ring_carrier (ThL jx) /\
                  x IN group_carrier (MoL jx) /\
                  y IN group_carrier (MoL jx)
                  ==> BL jx (eTL jx a x) y = BL jx x (eTL jx a y)) /\
             (!(x:X).
                  x IN group_carrier (MoL jx) /\
                  (!(y:X).
                       y IN group_carrier (MoL jx) ==> BL jx x y = ring_0 l)
                  ==> x = group_id (MoL jx)) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoL jx) /\
                         (!(y:X).
                         y IN group_carrier
                           (MoL jx) ==> BL jx x y = h y))) /\
             FrL jx SUBSET
             group_carrier (galois_group (subfield_generated qb {},qb) I) /\
             ring_carrier
             (subring_generated (ThL jx)
             (IMAGE (hTL jx) (ring_carrier l) UNION
              {ring_add (ThL jx) (rL jx g$1$1) (rL jx g$2$2) | g | 
              g IN
              FrL jx})) =
             ring_carrier (ThL jx) /\
             ~({x | x IN group_carrier (MoL jx) /\
                    (!(a:Z).
                         a IN ring_kernel (ThL jx,l) (piTL jx)
                         ==> 
                         eTL jx a x = group_id (MoL jx))} =
               {group_id (MoL jx)}) /\
             module_dimension l (MoL jx,(\(c:L) (x:X). eTL jx
                 (hTL jx c) x)) <=
             module_dimension l
             (subgroup_generated (MoL jx)
              {x | x IN group_carrier (MoL jx) /\
                   (!(a:Z).
                        a IN ring_kernel (ThL jx,l) (piTL jx)
                        ==> 
                        eTL jx a x = group_id (MoL jx))},
              (\(c:L) (x:X). eTL jx (hTL jx c) x)) *
             module_dimension l
             (ring_additive_group (ThL jx),
              (\(c:L) (t:Z). ring_mul (ThL jx) (hTL jx c) t)) /\
             residue_map (ThL (SUC jx),k) (pTL (SUC jx)) /\
             ring_homomorphism (l,ThL (SUC jx)) (hTL (SUC jx)) /\
             (!(c:L).
                  c IN ring_carrier l
                  ==> pTL (SUC jx) (hTL (SUC jx) c) = pl c) /\
             noetherian_ring (ThL (SUC jx)) /\
             adically_complete (ThL (SUC jx))
             (ring_kernel (ThL (SUC jx),k) (pTL (SUC jx))) /\
             (?(b:Z->bool).
                  FINITE b /\
                  module_basis l
                  (ring_additive_group (ThL (SUC jx)),
                   (\(c:L) (t:Z).
                        ring_mul (ThL (SUC jx)) (hTL (SUC jx) c) t))
                  b) /\
             galois_rep_adic (subfield_generated qb {},qb) I (ThL (SUC jx))
             (ring_kernel (ThL (SUC jx),k) (pTL (SUC jx)))
             (rL (SUC jx)) /\
             (!(q:num).
                  prime q /\
                  ~(q IN Smin) /\
                  (!(j:num). j < ni ==> ~(q = qi j)) /\
                  (!(j:num). SUC jx <= j /\ j < nl ==> ~(q = tl j))
                  ==> galois_rep_unramified_at (subfield_generated qb {},qb)
                      I
                      (general_linear_group (ThL (SUC jx)))
                      (rL (SUC jx))
                      q) /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_map (pTL (SUC jx)) (rL
                      (SUC jx) f) = r f) /\
             ring_homomorphism (ThL (SUC jx),l) (piTL (SUC jx)) /\
             (!(c:L).
                  c IN ring_carrier l ==> piTL (SUC jx) (hTL
                      (SUC jx) c) = c) /\
             (!(t:Z).
                  t IN ring_carrier (ThL (SUC jx))
                  ==> pl (piTL (SUC jx) t) = pTL (SUC jx) t) /\
             ~(IMAGE (piTL (SUC jx))
               {a | a IN ring_carrier (ThL (SUC jx)) /\
                    (!(b:Z).
                         b IN ring_kernel (ThL (SUC jx),l) (piTL (SUC jx))
                         ==> 
                         ring_mul (ThL (SUC jx)) a b =
                         ring_0 (ThL (SUC jx)))} =
               {ring_0 l}) /\
             module (ThL (SUC jx)) (MoL (SUC jx),eTL (SUC jx)) /\
             (?(b:X->bool).
                  FINITE b /\
                  module_basis l
                  (MoL (SUC jx),
                   (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x))
                  b) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx))
                  ==> module_homomorphism l
                      ((MoL (SUC jx),
                        (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                       ring_module l)
                      (BL (SUC jx) x)) /\
             (!(y:X).
                  y IN group_carrier (MoL (SUC jx))
                  ==> module_homomorphism l
                      ((MoL (SUC jx),
                        (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                       ring_module l)
                      (\(x:X). BL (SUC jx) x y)) /\
             (!(a:Z) (x:X) (y:X).
                  a IN ring_carrier (ThL (SUC jx)) /\
                  x IN group_carrier (MoL (SUC jx)) /\
                  y IN group_carrier (MoL (SUC jx))
                  ==> BL (SUC jx) (eTL (SUC jx) a x) y =
                      BL (SUC jx) x (eTL (SUC jx) a y)) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx)) /\
                  (!(y:X).
                       y IN group_carrier (MoL (SUC jx))
                       ==> 
                       BL (SUC jx) x y = ring_0 l)
                  ==> x = group_id (MoL (SUC jx))) /\
             (!(h:X->L).
                  module_homomorphism l
                  ((MoL (SUC jx),
                    (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
                   ring_module l)
                  h
                  ==> (?(x:X).
                         x IN group_carrier (MoL (SUC jx)) /\
                         (!(y:X).
                         y IN group_carrier (MoL (SUC jx))
                         ==> 
                         BL (SUC jx) x y = h y))) /\
             alL jx IN ring_carrier l /\
             pl (alL jx) = zl jx /\
             (!(f:A->A).
                  f IN
                  group_carrier
                  (decomposition_group (subfield_generated qb {},qb) I
                  (M (tl jx) INTER ring_carrier (ring_of_integers qb))) /\
                  (!(x:A).
                       x IN ring_carrier (ring_of_integers qb)
                       ==> 
                       ring_sub qb (f x) (ring_pow qb x (tl jx)) IN
                       M (tl jx))
                  ==> ring_add l
                      (ring_sub l (ring_pow l (alL jx) 2)
                      (ring_mul l
                       (ring_matrix_trace l
                       (ring_matrix_map (piTL (SUC jx)) (rL (SUC jx) f)))
                      (alL jx)))
                      (ring_of_num l (tl jx)) =
                      ring_0 l) /\
             ~(ring_sub l (ring_pow l (alL jx) 2) (ring_1 l) = ring_0 l) /\
             module_homomorphism l
             ((MoL (SUC jx),(\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x)),
              MoL jx,
              (\(c:L) (x:X). eTL jx (hTL jx c) x))
             (ioL jx) /\
             module_homomorphism l
             ((MoL jx,(\(c:L) (x:X). eTL jx (hTL jx c) x)),
              MoL (SUC jx),
              (\(c:L) (x:X). eTL (SUC jx) (hTL (SUC jx) c) x))
             (joL jx) /\
             (!(y:X) (x:X).
                  y IN group_carrier (MoL jx) /\
                  x IN group_carrier (MoL (SUC jx))
                  ==> BL (SUC jx) (joL jx y) x = BL jx y (ioL jx x)) /\
             dlL jx IN ring_carrier (ThL (SUC jx)) /\
             (!(x:X).
                  x IN group_carrier (MoL (SUC jx))
                  ==> joL jx (ioL jx x) = eTL (SUC jx) (dlL jx) x) /\
             ideal_generated l {piTL (SUC jx) (dlL jx)} =
             ideal_generated l
             {ring_sub l (ring_pow l (alL jx) 2) (ring_1 l)} /\
             IMAGE (ioL jx)
             {x | x IN group_carrier (MoL (SUC jx)) /\
                  (!(a:Z).
                       a IN ring_kernel (ThL (SUC jx),l) (piTL (SUC jx))
                       ==> 
                       eTL (SUC jx) a x = group_id (MoL (SUC jx)))} =
             {x | x IN group_carrier (MoL jx) /\
                  (!(a:Z).
                       a IN ring_kernel (ThL jx,l) (piTL jx)
                       ==> 
                       eTL jx a x = group_id (MoL jx))} /\
             (!(g:A->A).
                  g IN
                  group_carrier
                  (galois_group (subfield_generated qb {},qb) I)
                  ==> ring_matrix_trace l
                      (ring_matrix_map (piTL jx) (rL jx g)) =
                      ring_matrix_trace l
                      (ring_matrix_map (piTL (SUC jx)) (rL (SUC jx) g)))`];;

(* ------------------------------------------------------------------------- *)
(* A chain of insert rungs and above it a chain of rungs with a line;        *)
(* flat at p.                                                                *)
(* ------------------------------------------------------------------------- *)

let ml_rt_top2_flat_text =
  ml_rt_chain_texts_term ml_rt_chain2_texts_ants
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
     (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
     (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
     (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (qi:num->num)
     (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
     (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
     (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
     (imI:num->X->X) (jmI:num->X->X) (dlI:num->T) (nl:num) (tl:num->num)
     (zl:num->K) (sJ:T->Z) (ThL:num->Z ring) (hTL:num->L->Z)
     (pTL:num->Z->K) (rL:num->(A->A)->Z^2^2) (FrL:num->(A->A)->bool)
     (piTL:num->Z->L) (MoL:num->X group) (eTL:num->Z->X->X)
     (BL:num->X->X->L) (ioL:num->X->X) (joL:num->X->X) (dlL:num->Z)
     (alL:num->L). T`
   ((1--62) @ (119--129))
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
     (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (nl:num) (tl:num->num)
     (zl:num->K) (ThL:num->Z ring) (hTL:num->L->Z) (rL:num->(A->A)->Z^2^2)
     (MoL:num->X group) (eTL:num->Z->X->X).
      (?(b:X->bool). FINITE b /\ module_basis (ThL 0) (MoL 0,eTL 0) b) /\
      (!(rw:(A->A)->L^2^2).
           galois_rep_adic (subfield_generated qb {},qb) I l
           (ring_kernel (l,k) pl)
           rw /\
           (!(q:num).
                prime q /\
                ~(q IN Smin) /\
                (!(j:num). j < ni ==> ~(q = qi j)) /\
                (!(j:num). 0 <= j /\ j < nl ==> ~(q = tl j))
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
                    q) /\
           (!(j:num).
                0 <= j /\ j < nl
                ==> (?(z:L).
                         z IN ring_carrier l /\
                         pl z = zl j /\
                         ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I
                         l
                         rw
                         (tl j)
                         z))
           ==> (?(x:Z->L).
                    ring_homomorphism (ThL 0,l) x /\
                    (!(c:L). c IN ring_carrier l ==> x (hTL 0 c) = c) /\
                    (!(f:A->A).
                         f IN
                         group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                         ==> 
                         ring_matrix_trace l (ring_matrix_map x (rL 0 f)) =
                         ring_matrix_trace l (rw f))))`;;

(* ------------------------------------------------------------------------- *)
(* The two chains, then the rung at p on the top of the line chain:          *)
(* ordinary at p.                                                            *)
(* ------------------------------------------------------------------------- *)

let ml_rt_top2_ord_text =
  ml_rt_chain_texts_term ml_rt_chain2_texts_ants
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
     (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
     (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
     (pl:L->K) (delta':(A->A)->L) (d:num) (ni:num) (qi:num->num)
     (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
     (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
     (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
     (imI:num->X->X) (jmI:num->X->X) (dlI:num->T) (nl:num) (tl:num->num)
     (zl:num->K) (sJ:T->Z) (ThL:num->Z ring) (hTL:num->L->Z)
     (pTL:num->Z->K) (rL:num->(A->A)->Z^2^2) (FrL:num->(A->A)->bool)
     (piTL:num->Z->L) (MoL:num->X group) (eTL:num->Z->X->X)
     (BL:num->X->X->L) (ioL:num->X->X) (joL:num->X->X) (dlL:num->Z)
     (alL:num->L) (Tho:Z ring) (hTo:L->Z) (pTo:Z->K) (rTo:(A->A)->Z^2^2)
     (Fro:(A->A)->bool) (piTo:Z->L) (Moo:X group) (eTo:Z->X->X)
     (Bo:X->X->L) (im:X->X) (jm:X->X) (dl:Z) (P0:L^2^2) (alpha:L) (sg:A->A). T`
   ((1--40) @ [63] @ (41--62) @ (119--155) @ [89; 156; 91] @ (157--174) @
    [111; 112; 175; 176; 115; 116; 177; 118])
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
     (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (Moo:X group) (nl:num)
     (tl:num->num) (zl:num->K) (Tho:Z ring) (hTo:L->Z) (rTo:(A->A)->Z^2^2)
     (eTo:Z->X->X).
      (?(b:X->bool). FINITE b /\ module_basis Tho (Moo,eTo) b) /\
      (!(rw:(A->A)->L^2^2).
           galois_rep_adic (subfield_generated qb {},qb) I l
           (ring_kernel (l,k) pl)
           rw /\
           (!(q:num).
                prime q /\
                ~(q IN Smin) /\
                (!(j:num). j < ni ==> ~(q = qi j)) /\
                (!(j:num). 0 <= j /\ j < nl ==> ~(q = tl j))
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
                    q) /\
           (!(j:num).
                0 <= j /\ j < nl
                ==> (?(z:L).
                         z IN ring_carrier l /\
                         pl z = zl j /\
                         ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I
                         l
                         rw
                         (tl j)
                         z))
           ==> (?(x:Z->L).
                    ring_homomorphism (Tho,l) x /\
                    (!(c:L). c IN ring_carrier l ==> x (hTo c) = c) /\
                    (!(f:A->A).
                         f IN
                         group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                         ==> 
                         ring_matrix_trace l (ring_matrix_map x (rTo f)) =
                         ring_matrix_trace l (rw f))))`;;

(* ------------------------------------------------------------------------- *)
(* The two chains; strictly ordinary at p, with the rank clause of the       *)
(* insert rungs as an inequality.                                            *)
(* ------------------------------------------------------------------------- *)

let ml_rt_top2_strict_text =
  ml_rt_chain_texts_term ml_rt_chain2_texts_ants
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
     (Smin:num->bool) (p:num) (Vq:num->A->bool) (M:num->A->bool)
     (G':(A->A)group) (top':(A->A)topology) (res:(A->A)->A->A) (l:L ring)
     (pl:L->K) (delta':(A->A)->L) (d:num) (chi:(A->A)->L) (ni:num)
     (qi:num->num) (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
     (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
     (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
     (imI:num->X->X) (jmI:num->X->X) (dlI:num->T) (nl:num) (tl:num->num)
     (zl:num->K) (sJ:T->Z) (ThL:num->Z ring) (hTL:num->L->Z)
     (pTL:num->Z->K) (rL:num->(A->A)->Z^2^2) (FrL:num->(A->A)->bool)
     (piTL:num->Z->L) (MoL:num->X group) (eTL:num->Z->X->X)
     (BL:num->X->X->L) (ioL:num->X->X) (joL:num->X->X) (dlL:num->Z)
     (alL:num->L). T`
   ((1--29) @ [178; 179] @ (31--36) @ [38; 180] @ (39--55) @ [181] @
    (57--59) @ [182; 61; 183] @ (119--128) @ [184])
   `\(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
     (l:L ring) (pl:L->K) (ni:num) (qi:num->num) (nl:num) (tl:num->num)
     (zl:num->K) (ThL:num->Z ring) (hTL:num->L->Z) (rL:num->(A->A)->Z^2^2)
     (MoL:num->X group) (eTL:num->Z->X->X).
      (?(b:X->bool). FINITE b /\ module_basis (ThL 0) (MoL 0,eTL 0) b) /\
      (!(rw:(A->A)->L^2^2).
           galois_rep_adic (subfield_generated qb {},qb) I l
           (ring_kernel (l,k) pl)
           rw /\
           (!(q:num).
                prime q /\
                ~(q IN Smin) /\
                (!(j:num). j < ni ==> ~(q = qi j)) /\
                (!(j:num). 0 <= j /\ j < nl ==> ~(q = tl j))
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
           galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I l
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
                    q) /\
           (!(j:num).
                0 <= j /\ j < nl
                ==> (?(z:L).
                         z IN ring_carrier l /\
                         pl z = zl j /\
                         ml_galois_rep_line_at (subfield_generated qb {},qb)
                         I
                         l
                         rw
                         (tl j)
                         z))
           ==> (?(x:Z->L).
                    ring_homomorphism (ThL 0,l) x /\
                    (!(c:L). c IN ring_carrier l ==> x (hTL 0 c) = c) /\
                    (!(f:A->A).
                         f IN
                         group_carrier
                         (galois_group (subfield_generated qb {},qb) I)
                         ==> 
                         ring_matrix_trace l (ring_matrix_map x (rL 0 f)) =
                         ring_matrix_trace l (rw f))))`;;

the_interface := ml_rt_chain2_texts_saved_interface;;
type_invention_error := ml_rt_chain2_texts_saved_tie;;
