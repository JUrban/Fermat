(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the theta    *)
(* theorem. The dihedral eigensystem of a Hecke character of a quadratic     *)
(* extension is the eigensystem of a bounded genuine cuspidal                *)
(* realization.                                                              *)
(*                                                                           *)
(* DIHEDRAL_THETA_CUSP_REALIZABLE                                            *)
(*     Let k and m be number fields on one type, m of degree 2 over k (the   *)
(*     inclusion is I), k without real embedding, and chi a Hecke character  *)
(*     of m of finite order such that some prime of k has two primes P1, P2  *)
(*     of m over it with chi unramified at both and chi(P1) <> chi(P2)       *)
(*     (chi(Q) = chi(uniformizer_idele m Q)). Then there are a nonzero       *)
(*     ideal N of the integers of k, a finite set s of primes of k and       *)
(*     complex functions a, b on the primes of k with a P = chi(P1) +        *)
(*     chi(P2), b P = chi(P1) chi(P2) at the primes P outside s with two     *)
(*     primes P1, P2 of m over P, and a P = 0, b P = -chi(Q) at those with   *)
(*     a prime Q of residue degree 2 over P, such that (N,a,b) is            *)
(*     arith_bounded_genuine_cusp_realizable (FLT/cusprealization.ml)        *)
(*     at production_pins k (siegel_union k t c u d1 d2) for every finite    *)
(*     set t of elements of GL2 of the adeles of k and all 0 < c, 0 < d1.    *)
(*                                                                           *)
(* Proof: DIHEDRAL_THETA_CUSP_REALIZABLE_OF_DATUM                            *)
(* (FLT/thetarealization.ml: the theta lift of a theta kernel datum          *)
(* is such a realization) at the type of the vectors of the datum of the     *)
(* Weil representations, and THETA_KERNEL_DATUM_EXISTS                       *)
(* (FLT/thetapoisson.ml: the families of local Schwartz functions and        *)
(* Gaussian parameters of FLT/thetakernel.ml are a theta kernel              *)
(* datum).                                                                   *)
(*                                                                           *)
(* Loading: the two needs lines below in this order (thetarealization.ml     *)
(* first: its chain begins with thetasum.ml); the file sets its numeral      *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetadihedral_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetarealization.ml";;
type_invention_error := false;;
needs "FLT/thetapoisson.ml";;
type_invention_error := thetadihedral_saved_tie;;

let thetadihedral_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let DIHEDRAL_THETA_CUSP_REALIZABLE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (?P P1 P2. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\
                   prime_ideal (ring_of_integers m) P1 /\
                   IMAGE I P SUBSET P1 /\
                   prime_ideal (ring_of_integers m) P2 /\
                   IMAGE I P SUBSET P2 /\
                   ~(P1 = P2) /\
                   hecke_unramified_at m chi P1 /\
                   hecke_unramified_at m chi P2 /\
                   ~(chi(uniformizer_idele m P1) =
                     chi(uniformizer_idele m P2)))
        ==> ?N a b s.
              hecke_eigensystem k complex_ring (N,a,b) /\ FINITE s /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN s)
                   ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                                IMAGE I P SUBSET P1 /\
                                prime_ideal (ring_of_integers m) P2 /\
                                IMAGE I P SUBSET P2 /\
                                ~(P1 = P2)
                                ==> a P = chi(uniformizer_idele m P1) +
                                          chi(uniformizer_idele m P2) /\
                                    b P = chi(uniformizer_idele m P1) *
                                          chi(uniformizer_idele m P2)) /\
                       (!Q. prime_ideal (ring_of_integers m) Q /\
                            IMAGE I P SUBSET Q /\
                            residue_degree
                             (ring_of_integers k,ring_of_integers m) I Q = 2
                            ==> a P = Cx(&0) /\
                                b P = --chi(uniformizer_idele m Q))) /\
              !t c u d1 d2.
                 FINITE t /\
                 t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
                 &0 < c /\ &0 < d1
                 ==> arith_bounded_genuine_cusp_realizable k
                       (production_pins k (siegel_union k t c u d1 d2))
                       (N,a,b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE
   [hd(snd(dest_type(type_of `theta_weil_space (k:A ring,m:A ring)`))),
    `:X`] DIHEDRAL_THETA_CUSP_REALIZABLE_OF_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`theta_weil_space (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_eps (k:A ring,m:A ring)`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `theta_weil_level (k:A ring,m:A ring) chi`;
    `theta_weil_bad (k:A ring,m:A ring) chi`] THEN
  MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[]);;

the_interface := thetadihedral_saved_interface;;
