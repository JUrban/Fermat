(* ========================================================================= *)
(* Named-hypothesis definitions: the inputs of the Galois-representation     *)
(* step on J_1(M) (Hecke and diamond operators commute, the rational         *)
(* rank-two family, the Frobenius quadratic relation, inertia fixing and the *)
(* two inertia relations at q), and the statement of that step. Each _hyp    *)
(* definition is a hypothesis used only as a theorem antecedent, never an    *)
(* axiom. The helper definitions norm_free_reps_at, norm_free_end and        *)
(* norm_free_part_at give the image of x |-> CARD(S) x - sum over S of <d> x *)
(* on J_1(M), for S the diamond representatives congruent to 1 mod M DIV q.  *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/mf_primitiveform.ml";;
needs "FLT/jonetatecomm.ml";;
needs "FLT/galrep.ml";;

let jone_frobenius_quadratic_hyp = new_definition
 `jone_frobenius_quadratic_hyp (k:B ring) (h:real->B) <=>
  !(M:num) (p:num) (l:num) v m sg x.
    algebraically_closed_field k /\ algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime l /\ ~(l divides M * p) /\
    hecke_diamond_commute_bar k h M /\ valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg /\
    x IN group_carrier(tate_module (jone k h M) p)
    ==> let T = tate_module (jone k h M) p
        and e = hecke_module_one_bar k h M
        and gal = \c (n:num). IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) sg))) (c n) in
        group_mul T
         (group_mul T (tate_hecke_rep_one e (diamond_gen l) (gal (gal x)))
           (group_inv T (tate_hecke_rep_one e (hecke_gen_one l) (gal x))))
         (group_pow T x l) = group_id T`;;

let jone_inertia_fix_hyp = new_definition
 `jone_inertia_fix_hyp (k:B ring) (h:real->B) <=>
  !(M:num) (p:num) (l:num) v m sg x.
    algebraically_closed_field k /\ algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime l /\ ~(l divides M * p) /\
    valuation_lies_over k (v,m) l /\
    sg IN group_carrier(inertia_group(rational_field,k) h
                         (subring_generated k v) m) /\
    x IN group_carrier(tate_module (jone k h M) p)
    ==> (\n:num. IMAGE (frag_extend (frag_of o
                   IMAGE (laurent_coeffmap (k,k) sg))) (x n)) = x`;;

let norm_free_reps_at = new_definition
 `norm_free_reps_at (M:num) (q:num) =
    {d:num | d < M /\ coprime(d,M) /\ (d == 1) (mod (M DIV q))}`;;

let norm_free_end = new_definition
 `norm_free_end (k:B ring) (h:real->B) (M:num) (S:num->bool) =
    \x. group_mul (jone k h M) (group_pow (jone k h M) x (CARD S))
         (group_inv (jone k h M)
           (group_sum (jone k h M) S (\d. diamond_one_bar k h M d x)))`;;

let norm_free_part_at = new_definition
 `norm_free_part_at (k:B ring) (h:real->B) (M:num) (q:num) =
    IMAGE (norm_free_end k h M (norm_free_reps_at M q))
          (group_carrier(jone k h M))`;;
