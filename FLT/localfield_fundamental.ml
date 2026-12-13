(* ========================================================================= *)
(* Local fundamental classes at the completions of a Galois extension of     *)
(* number fields.                                                            *)
(*                                                                           *)
(* For a Galois extension l/k of number fields, a prime W of l over a        *)
(* nonzero prime P of k, the completions K_P and L_W, an embedding ph of L_W *)
(* into an algebraically closed field c over which K_P is algebraic, and a   *)
(* class u in H^2(D_W,L_W^x), the data of the texts below say that the image *)
(* of u under the restriction map G_{K_P} -> D_W and ph is the inflated      *)
(* carry class of a Frobenius coset s of the unramified extension of degree  *)
(* |D_W| and of a uniformizer t: u is the local fundamental class.           *)
(*                                                                           *)
(* The first part puts K_P in the p-adic setting (finite over Q_q, the       *)
(* completed integers as the integral closure of Z_q, a residue field of     *)
(* |O_k/P| elements), defines the restriction map, pointwise by ph(g_W(y)) = *)
(* g(ph y), as a continuous homomorphism G_{K_P} -> D_W, and shows that the  *)
(* compatible map along it and ph is a homomorphism into the Brauer group.   *)
(* The second part proves the texts from the class field theory of local     *)
(* fields (ANT/local_cohomology.ml, ANT/local_extension_class.ml): K_P is a  *)
(* local field and L_W a finite Galois extension of it with group D_W        *)
(* (FLT/localfield_completion_local.ml), and the class with the data is      *)
(* the class that corresponds to the fundamental class of L_W over K_P.      *)
(* ========================================================================= *)

needs "FLT/adele_galois.ml";;
needs "FLT/localfield_brauerunr.ml";;
needs "FLT/localfield_brauerinv.ml";;

let localfield_fundamental_saved_interface = !the_interface;;
prioritize_num();;

needs "FLT/localfield_completion_local.ml";;
needs "ANT/local_extension_class.ml";;

(* ------------------------------------------------------------------------- *)
(* The p-adic structure of the completion K_P. For a nonzero prime P of O_k  *)
(* over the rational prime q, the isomorphism of Q_q with the completion of  *)
(* the prime field at (q) maps Z_q onto the completed integers; through it   *)
(* K_P is a finite extension of Q_q, the integral closure of Z_q in K_P is   *)
(* the image of the completed O_k, and for t in P of valuation 1 the image   *)
(* of t generates its maximal ideal, with a residue field of |O_k/P|         *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_PRIME_SUBFIELD_COMPLETION_INTEGERS = prove
 (`!(k:A ring) p p0 kp h.
        field k /\ ring_char k = 0 /\ prime p /\
        p0 = {ring_of_int k n | &p divides n} /\
        kp = fraction_ring(adic_completion_ring
              (ring_of_integers(subfield_generated k {})) p0) /\
        h = fraction_field_map
             (padic_integer_ring p,padic_number_field p)
             (padic_integer_inclusion p) kp
             (ring_fractionate
               (adic_completion_ring
                 (ring_of_integers(subfield_generated k {})) p0)
               {a | ring_regular
                     (adic_completion_ring
                       (ring_of_integers(subfield_generated k {})) p0)
                     a} o
              adic_completion_ring_hom
               (ring_of_integers(subfield_generated k {})) p0
               (ring_of_int k))
        ==> !z. z IN ring_carrier(padic_integer_ring p)
                ==> h(padic_integer_inclusion p z) =
                    ring_fractionate
                     (adic_completion_ring
                       (ring_of_integers(subfield_generated k {})) p0)
                     {a | ring_regular
                           (adic_completion_ring
                             (ring_of_integers(subfield_generated k {}))
                             p0) a}
                     (adic_completion_ring_hom
                       (ring_of_integers(subfield_generated k {})) p0
                       (ring_of_int k) z)`,
  REWRITE_TAC[padic_number_field; padic_integer_ring; padic_integer_inclusion;
              padic_integer_map] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (integer_ring,ring_of_integers(subfield_generated (k:A ring) {}))
     (ring_of_int k)`
  MP_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC
       `ring_of_integers(subfield_generated (k:A ring) {})`
       RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; INTEGER_RING] THEN
      SET_TAC[];
      ASM_SIMP_TAC[RING_OF_INT_EQ;
                   INTEGER_RULE `!x y:int. (x == y) (mod &0) <=> x = y`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:A->int` o REWRITE_RULE[ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_RING; IN_UNIV]) THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(subfield_generated (k:A ring) {}))
               {ring_of_int k n | &p divides n} /\
    IMAGE (ring_of_int k) (ideal_generated integer_ring {&p}) SUBSET
    {ring_of_int k n | &p divides n} /\
    IMAGE (t:A->int) {ring_of_int k n | &p divides n} SUBSET
    ideal_generated integer_ring {&p}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `{ring_of_int (k:A ring) n | &p divides n} =
        {y | y IN ring_carrier(ring_of_integers(subfield_generated k {})) /\
             (t:A->int) y IN {x | &p divides x}}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC) THEN
          ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_ELIM_THM;
                       IN_UNIV] THEN
          MESON_TAC[];
          STRIP_TAC THEN EXISTS_TAC `(t:A->int) y` THEN ASM_SIMP_TAC[]];
        MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `integer_ring` THEN
        ASM_REWRITE_TAC[GSYM INTEGER_RING_IDEAL_GENERATED_SING;
                        RING_IDEAL_IDEAL_GENERATED]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `ring_of_integers(subfield_generated (k:A ring) {})`;
    `ring_of_int (k:A ring)`; `t:A->int`;
    `ideal_generated integer_ring {&p}`;
    `{ring_of_int (k:A ring) n | &p divides n}`]
   ADIC_COMPLETION_RING_HOM_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[padic_number_field; padic_integer_ring;
                  padic_integer_inclusion] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring integer_ring (ideal_generated integer_ring {&p}),
      fraction_ring
       (adic_completion_ring
         (ring_of_integers(subfield_generated (k:A ring) {}))
         {ring_of_int k n | &p divides n}))
     (ring_fractionate
       (adic_completion_ring
         (ring_of_integers(subfield_generated k {}))
         {ring_of_int k n | &p divides n})
       {a | ring_regular
             (adic_completion_ring
               (ring_of_integers(subfield_generated k {}))
               {ring_of_int k n | &p divides n}) a} o
      adic_completion_ring_hom
       (ring_of_integers(subfield_generated k {}))
       {ring_of_int k n | &p divides n} (ring_of_int k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT THEN
    EXISTS_TAC
     `adic_completion_ring
       (ring_of_integers(subfield_generated (k:A ring) {}))
       {ring_of_int k n | &p divides n}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    MATCH_MP_TAC(ISPECL
     [`adic_completion_ring
        (ring_of_integers(subfield_generated (k:A ring) {}))
        {ring_of_int k n | &p divides n}`;
      `adic_completion_ring integer_ring (ideal_generated integer_ring {&p})`]
     INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE) THEN
    EXISTS_TAC
     `adic_completion_ring_hom integer_ring (ideal_generated integer_ring {&p})
        (t:A->int)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                    RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring integer_ring (ideal_generated integer_ring {&p})`;
    `fraction_ring(adic_completion_ring integer_ring
                    (ideal_generated integer_ring {&p}))`;
    `ring_fractionate
      (adic_completion_ring integer_ring (ideal_generated integer_ring {&p}))
      {u | ring_regular
            (adic_completion_ring integer_ring
              (ideal_generated integer_ring {&p})) u}`;
    `fraction_ring
      (adic_completion_ring
        (ring_of_integers(subfield_generated (k:A ring) {}))
        {ring_of_int k n | &p divides n})`;
    `ring_fractionate
       (adic_completion_ring
         (ring_of_integers(subfield_generated (k:A ring) {}))
         {ring_of_int k n | &p divides n})
       {a | ring_regular
             (adic_completion_ring
               (ring_of_integers(subfield_generated k {}))
               {ring_of_int k n | &p divides n}) a} o
      adic_completion_ring_hom
       (ring_of_integers(subfield_generated k {}))
       {ring_of_int k n | &p divides n} (ring_of_int k)`]
   FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[field_of_fractions]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:num->int->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[o_THM]);;

let NUMBER_FIELD_COMPLETION_PADIC_FINITE_EXTENSION = prove
 (`!k:A ring P q.
     number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\
     prime q /\ ring_of_num k q IN P
     ==> finite_extension(padic_number_field q,(fraction_ring(
                         adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))))
       ((fraction_field_map ((adic_completion_ring (ring_of_integers(
                                 subfield_generated (k:A ring) {}))
                     {ring_of_int (k:A ring) n | &q divides n}),(
                     fraction_ring (adic_completion_ring (ring_of_integers(
                                       subfield_generated (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n})))
         (ring_fractionate (adic_completion_ring (ring_of_integers(
                            subfield_generated (k:A ring) {}))
                {ring_of_int (k:A ring) n | &q divides n}) {a |
                ring_regular (adic_completion_ring (ring_of_integers(
                                  subfield_generated (k:A ring) {}))
                      {ring_of_int (k:A ring) n | &q divides n}) a})
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                (P:A->bool))) ((ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
               o adic_completion_ring_hom (ring_of_integers (k:A ring))
               (P:A->bool) (I:A->A))) o (fraction_field_map
              (padic_integer_ring q,padic_number_field q)
              (padic_integer_inclusion q) (fraction_ring (
                          adic_completion_ring (ring_of_integers(
                                      subfield_generated (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}))
              ((ring_fractionate (adic_completion_ring (ring_of_integers(
                                  subfield_generated (k:A ring) {}))
                      {ring_of_int (k:A ring) n | &q divides n})
                {a | ring_regular (adic_completion_ring (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n}) a}) o
               adic_completion_ring_hom (ring_of_integers(
                           subfield_generated (k:A ring) {}))
               {ring_of_int (k:A ring) n | &q divides n}
               (ring_of_int (k:A ring))))) /\
         (!z. z IN ring_carrier(padic_integer_ring q)
              ==> ((fraction_field_map ((adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                {ring_of_int (k:A ring) n | &q divides n})
                            ,(fraction_ring (adic_completion_ring
                                    (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                    {ring_of_int (k:A ring) n | &q divides
                                     n}))) (ring_fractionate (
                                adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                                {ring_of_int (k:A ring) n | &q divides n})
                          {a | ring_regular (adic_completion_ring
                                 (ring_of_integers(subfield_generated
                                        (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n})
                           a}) (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) (P:A->bool)))
                    ((ring_fractionate (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))
                      {a | ring_regular (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     o adic_completion_ring_hom
                     (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A)))
                   o (fraction_field_map
                      (padic_integer_ring q,padic_number_field q)
                      (padic_integer_inclusion q) (fraction_ring
                            (adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                      ((ring_fractionate (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})
                         a}) o adic_completion_ring_hom (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n}
                       (ring_of_int (k:A ring)))))
                (padic_integer_inclusion q z) IN (IMAGE (ring_fractionate
                            (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))
                            {a | ring_regular (adic_completion_ring
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool)) a}) (ring_carrier
                            (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))))
                  )`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `field(k:A ring) /\ ring_char k = 0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC]) THEN
  (SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring)) /\
   dedekind_domain
   (ring_of_integers(subfield_generated (k:A ring) {})) /\
   ring_monomorphism((
               ring_of_integers(subfield_generated (k:A ring) {}))
           ,(ring_of_integers (k:A ring))) (I:A->A)` STRIP_ASSUME_TAC
   THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_SUBFIELD] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`]
           FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!n. ring_of_int (k:A ring) n IN P <=> &q divides n`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `P:A->bool`; `q:num`]
          RING_OF_INT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED;
            RING_OF_NUM_SUBRING_GENERATED] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ring_of_integers]; SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `{ring_of_int (k:A ring) n | &q divides n} = {x | x IN
         ring_carrier
         (ring_of_integers(subfield_generated (k:A ring) {})) /\
         (I:A->A) x IN P}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; I_THM] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~({ring_of_int (k:A ring) n | &q divides n} = {ring_0
               (ring_of_integers(subfield_generated (k:A ring) {}))})
     ` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY;
                NOT_FORALL_THM] THEN
    EXISTS_TAC `ring_of_num (k:A ring) q` THEN
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `&q:int` THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
      ASM_SIMP_TAC[RING_OF_NUM_EQ_0; PRIME_IMP_NZ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO; DIVIDES_REFL]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~((ramification_index ((ring_of_integers(
                                 subfield_generated (k:A ring) {}))
                       ,(ring_of_integers (k:A ring))) (I:A->A) P) = 0) /\
   ~((residue_degree ((ring_of_integers(subfield_generated (k:A ring)
                        {})),(ring_of_integers (k:A ring)))
      (I:A->A) P) = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DEDEKIND_RAMIFICATION_INDEX_NONZERO THEN
      UNDISCH_TAC `~({ring_of_int (k:A ring) n | &q divides n} =
              {ring_0 (ring_of_integers(subfield_generated (k:A ring)
                           {}))})` THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ASM_SIMP_TAC[RESIDUE_DEGREE_PRIME_SUBFIELD] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`]
             NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`(ring_of_integers(subfield_generated (k:A ring)
                          {}))`; `(ring_of_integers (k:A ring))`;
               `I:A->A`; `P:A->bool`;
               `{ring_of_int (k:A ring) n | &q divides n}`; `(
                     ramification_index ((ring_of_integers(
                                       subfield_generated (k:A ring)
                                       {})),(ring_of_integers
                                 (k:A ring))) (I:A->A) P)`; `(
                     residue_degree ((ring_of_integers(subfield_generated
                                       (k:A ring) {})),(
                                 ring_of_integers (k:A ring))) (I:A->A) P)
                 `; `(fraction_ring (adic_completion_ring (
                                   ring_of_integers(subfield_generated
                                       (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}))`;
               `(fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool)))`;
               `(fraction_field_map ((adic_completion_ring (
                                     ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}),(
                             fraction_ring (adic_completion_ring
                                   (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                   {ring_of_int (k:A ring) n | &q divides
                                    n}))) (ring_fractionate (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n})
                       {a | ring_regular (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}) a})
                 (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)))
                 ((ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))
                   {a | ring_regular (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
                  adic_completion_ring_hom (ring_of_integers (k:A ring))
                  (P:A->bool) (I:A->A)))`]
         DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    STRIP_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `q:num`;
               `{ring_of_int (k:A ring) n | &q divides n}`; `(
                     fraction_ring (adic_completion_ring (ring_of_integers(
                                       subfield_generated (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}))`;
               `(fraction_field_map
                 (padic_integer_ring q,padic_number_field q)
                 (padic_integer_inclusion q) (fraction_ring (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                 ((ring_fractionate (adic_completion_ring (
                                 ring_of_integers(subfield_generated
                                     (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n})
                   {a | ring_regular (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}) a}) o
                  adic_completion_ring_hom (ring_of_integers(
                              subfield_generated (k:A ring) {}))
                  {ring_of_int (k:A ring) n | &q divides n}
                  (ring_of_int (k:A ring))))`]
         PADIC_NUMBER_FIELD_PRIME_SUBFIELD_COMPLETION) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`;
               `{ring_of_int (k:A ring) n | &q divides n}`; `(
                     fraction_ring (adic_completion_ring (ring_of_integers(
                                       subfield_generated (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}))`;
               `(fraction_field_map
                 (padic_integer_ring q,padic_number_field q)
                 (padic_integer_inclusion q) (fraction_ring (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                 ((ring_fractionate (adic_completion_ring (
                                 ring_of_integers(subfield_generated
                                     (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n})
                   {a | ring_regular (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}) a}) o
                  adic_completion_ring_hom (ring_of_integers(
                              subfield_generated (k:A ring) {}))
                  {ring_of_int (k:A ring) n | &q divides n}
                  (ring_of_int (k:A ring))))`]
         PADIC_NUMBER_FIELD_PRIME_SUBFIELD_COMPLETION_INTEGERS) THEN
  REWRITE_TAC[ASSUME `field (k:A ring)`; ASSUME `ring_char (k:A ring) =
          0`; ASSUME `prime q`] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  (SUBGOAL_THEN `field (fraction_ring (adic_completion_ring (
                       ring_of_integers(subfield_generated (k:A ring) {}))
               {ring_of_int (k:A ring) n | &q divides n})) /\ field
   (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (P:A->bool)))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FRACTION_FIELD] THEN CONJ_TAC THEN
    MATCH_MP_TAC DEDEKIND_IMP_INTEGRAL_DOMAIN THEN MATCH_MP_TAC
      DVR_IMP_DEDEKIND THEN
    MATCH_MP_TAC(MESON[DEDEKIND_ADIC_COMPLETION] `!(r:A ring) P.
            dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) ==>
            DVR(adic_completion_ring r P)`) THENL
     [UNDISCH_TAC `~({ring_of_int (k:A ring) n | &q divides n} =
            {ring_0
             (ring_of_integers(subfield_generated (k:A ring) {}))})
        ` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN EXISTS_TAC
        `(ring_of_integers (k:A ring))` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_ideal
   (ring_of_integers(subfield_generated (k:A ring) {}))
   {ring_of_int (k:A ring) n | &q divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    ONCE_REWRITE_TAC[ASSUME `{ring_of_int (k:A ring) n | &q divides n} =
            {x | x IN ring_carrier
             (ring_of_integers(subfield_generated (k:A ring) {}))
             /\ (I:A->A) x IN P}`] THEN
    MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN EXISTS_TAC
      `(ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC]) THEN
  (UNDISCH_TAC `{ring_of_int (k:A ring) n | &q divides n} = {x | x IN
         ring_carrier
         (ring_of_integers(subfield_generated (k:A ring) {})) /\
         (I:A->A) x IN P}` THEN DISCH_THEN(K ALL_TAC)) THEN
  (SUBGOAL_THEN `ring_homomorphism(adic_completion_ring integer_ring
         (ideal_generated integer_ring {&q}),(adic_completion_ring
               (ring_of_integers(subfield_generated (k:A ring) {}))
               {ring_of_int (k:A ring) n | &q divides n})) (
         adic_completion_ring_hom
         (ring_of_integers(subfield_generated (k:A ring) {}))
         {ring_of_int (k:A ring) n | &q divides n}
         (ring_of_int (k:A ring)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(ring_of_integers(subfield_generated
                            (k:A ring) {}))`; `ring_of_int
                (k:A ring)`; `ideal_generated integer_ring {&q}`;
                `{ring_of_int (k:A ring) n | &q divides n}`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `(ring_of_integers(subfield_generated (k:A ring) {}))`
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
        REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_SUBFIELD_GENERATED];
        REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        MESON_TAC[]];
      SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `finite_extension((fraction_ring (adic_completion_ring
                     (ring_of_integers(subfield_generated (k:A ring) {}))
                     {ring_of_int (k:A ring) n | &q divides n})),(
               fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))
   (fraction_field_map ((adic_completion_ring (ring_of_integers(
                            subfield_generated (k:A ring) {}))
                {ring_of_int (k:A ring) n | &q divides n}),(fraction_ring
                (adic_completion_ring (ring_of_integers(subfield_generated
                             (k:A ring) {}))
                 {ring_of_int (k:A ring) n | &q divides n}))) (
          ring_fractionate (adic_completion_ring (ring_of_integers(
                            subfield_generated (k:A ring) {}))
                {ring_of_int (k:A ring) n | &q divides n}) {a |
                ring_regular (adic_completion_ring (ring_of_integers(
                                  subfield_generated (k:A ring) {}))
                      {ring_of_int (k:A ring) n | &q divides n}) a})
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           (P:A->bool))) ((ring_fractionate (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))
                {a | ring_regular (adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
          adic_completion_ring_hom (ring_of_integers (k:A ring))
          (P:A->bool) (I:A->A)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(fraction_field_map ((adic_completion_ring (
                                       ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n})
                             ,(fraction_ring (adic_completion_ring
                                     (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                     {ring_of_int (k:A ring) n | &q
                                      divides n}))) (ring_fractionate
                           (adic_completion_ring (ring_of_integers(
                                        subfield_generated (k:A ring) {}))
                            {ring_of_int (k:A ring) n | &q divides n})
                           {a | ring_regular (adic_completion_ring
                                  (ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                                  {ring_of_int (k:A ring) n | &q divides n})
                            a}) (fraction_ring(adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                     ((ring_fractionate (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))
                       {a | ring_regular (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)) a})
                      o adic_completion_ring_hom
                      (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A)))
                  `; `(fraction_ring (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                        (k:A ring) {}))
                            {ring_of_int (k:A ring) n | &q divides n}))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)))`]
          EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[field_extension; MULT_EQ_0];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `(fraction_ring
          (adic_completion_ring
           (ring_of_integers(subfield_generated (k:A ring) {}))
           {ring_of_int (k:A ring) n | &q divides n}))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[ASSUME `field (fraction_ring (adic_completion_ring
                        (ring_of_integers(subfield_generated (k:A ring) {}))
                        {ring_of_int (k:A ring) n | &q divides n}))`] THEN
      FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(adic_completion_ring_hom
          (ring_of_integers(subfield_generated (k:A ring) {}))
          {ring_of_int (k:A ring) n | &q divides n}
          (ring_of_int (k:A ring))) z IN ring_carrier (
          adic_completion_ring
          (ring_of_integers(subfield_generated (k:A ring) {}))
          {ring_of_int (k:A ring) n | &q divides n})` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring integer_ring
      (ideal_generated integer_ring {&q})` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(z:num->int->bool) IN ring_carrier
      (padic_integer_ring q)` THEN
    REWRITE_TAC[padic_integer_ring];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
                            `(z:num->int->bool) IN ring_carrier
                            (padic_integer_ring q)`)]) o
    check (fun th -> is_forall(concl th) && free_in
           `padic_integer_inclusion q` (concl th))) THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(
                                  adic_completion_ring_hom (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                        (k:A ring) n | &q divides n}
                                  (ring_of_int (k:A ring))) z IN
                            ring_carrier (adic_completion_ring (
                                        ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                        (k:A ring) n | &q divides n})`)])
          o
    check (fun th -> is_forall(concl th) && free_in `(ring_fractionate
                 (adic_completion_ring (ring_of_integers(
                              subfield_generated (k:A ring) {}))
                  {ring_of_int (k:A ring) n | &q divides n}) {a |
                       ring_regular (adic_completion_ring (
                                     ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}) a})
             ` (concl th))) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `(adic_completion_ring
          (ring_of_integers(subfield_generated (k:A ring) {}))
          {ring_of_int (k:A ring) n | &q divides n})` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]));;

let NUMBER_FIELD_COMPLETION_PADIC_INTEGERS = prove
 (`!k:A ring P q.
     number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\
     prime q /\ ring_of_num k q IN P
     ==> {x | integral_element (padic_integer_ring q,(fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))))
          (((fraction_field_map ((adic_completion_ring (ring_of_integers(
                                     subfield_generated (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n}),(
                         fraction_ring (adic_completion_ring (
                                       ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})))
             (ring_fractionate (adic_completion_ring (ring_of_integers(
                                subfield_generated (k:A ring) {}))
                    {ring_of_int (k:A ring) n | &q divides n}) {a |
                    ring_regular (adic_completion_ring (ring_of_integers(
                                      subfield_generated (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}) a})
             (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) (P:A->bool)))
             ((ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))
               {a | ring_regular (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
              adic_completion_ring_hom (ring_of_integers (k:A ring))
              (P:A->bool) (I:A->A))) o (fraction_field_map
                  (padic_integer_ring q,padic_number_field q)
                  (padic_integer_inclusion q) (fraction_ring (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}))
                  ((ring_fractionate (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n})
                    {a | ring_regular (adic_completion_ring (
                                   ring_of_integers(subfield_generated
                                       (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}) a})
                   o adic_completion_ring_hom (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}
                   (ring_of_int (k:A ring))))) o padic_integer_inclusion q)
          x} = (IMAGE (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))
                   {a | ring_regular (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool)) a})
             (ring_carrier (adic_completion_ring
                    (ring_of_integers (k:A ring)) (P:A->bool))))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `q:num`]
         NUMBER_FIELD_COMPLETION_PADIC_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `DVR
   (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)) /\
   maximal_ideal
   (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
   (ideal_generated
    (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
    (IMAGE
     (adic_completion_ring_map (ring_of_integers (k:A ring)) (P:A->bool))
     P)) /\ field_of_fractions ((adic_completion_ring
               (ring_of_integers (k:A ring)) (P:A->bool)),(fraction_ring(
                     adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool)))) (ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
         {a | ring_regular
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
          a})` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `P:A->bool`]
          DEDEKIND_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      STRIP_TAC THEN
    ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR_IMP_DEDEKIND];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `valuation_subring (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) (P:A->bool))) (IMAGE
         (ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
          {a | ring_regular (adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool)) a})
         (ring_carrier
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))))
     ` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool))`; `(fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)))`;
                `(ring_fractionate (adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))
                  {a | ring_regular (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)) a})`;
                `(ideal_generated (adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))
                  (IMAGE (adic_completion_ring_map
                         (ring_of_integers (k:A ring)) (P:A->bool)) P))`]
          DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC VALUATION_SUBRING_DEDEKIND_VALUATION THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `DVR
      (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))`
      THEN ASM_REWRITE_TAC[DVR; GSYM MAXIMAL_IDEAL_0];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism((padic_integer_ring q),(fraction_ring(
                     adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool)))) (((fraction_field_map ((
                                 adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n})
                             ,(fraction_ring (adic_completion_ring
                                     (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                     {ring_of_int (k:A ring) n | &q
                                      divides n}))) (ring_fractionate
                           (adic_completion_ring (ring_of_integers(
                                        subfield_generated (k:A ring) {}))
                            {ring_of_int (k:A ring) n | &q divides n})
                           {a | ring_regular (adic_completion_ring
                                  (ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                                  {ring_of_int (k:A ring) n | &q divides n})
                            a}) (fraction_ring(adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                     ((ring_fractionate (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))
                       {a | ring_regular (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)) a})
                      o adic_completion_ring_hom
                      (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A)))
               o (fraction_field_map
                  (padic_integer_ring q,padic_number_field q)
                  (padic_integer_inclusion q) (fraction_ring (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}))
                  ((ring_fractionate (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n})
                    {a | ring_regular (adic_completion_ring (
                                   ring_of_integers(subfield_generated
                                       (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}) a})
                   o adic_completion_ring_hom (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}
                   (ring_of_int (k:A ring))))) o
         (padic_integer_inclusion q))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
    `(padic_number_field q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD) THEN
        ASM_SIMP_TAC[field_of_fractions];
      UNDISCH_TAC `finite_extension((padic_number_field q),(fraction_ring(
                          adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool))))
        ((fraction_field_map ((adic_completion_ring (ring_of_integers(
                                  subfield_generated (k:A ring) {}))
                      {ring_of_int (k:A ring) n | &q divides n}),(
                      fraction_ring (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                        (k:A ring) {}))
                            {ring_of_int (k:A ring) n | &q divides n})))
          (ring_fractionate (adic_completion_ring (ring_of_integers(
                             subfield_generated (k:A ring) {}))
                 {ring_of_int (k:A ring) n | &q divides n}) {a |
                 ring_regular (adic_completion_ring (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n}) a})
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool))) ((
                      ring_fractionate (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))
                      {a | ring_regular (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)) a})
                o adic_completion_ring_hom (ring_of_integers (k:A ring))
                (P:A->bool) (I:A->A))) o (fraction_field_map
               (padic_integer_ring q,padic_number_field q)
               (padic_integer_inclusion q) (fraction_ring (
                           adic_completion_ring (ring_of_integers(
                                       subfield_generated (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}))
               ((ring_fractionate (adic_completion_ring (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n})
                 {a | ring_regular (adic_completion_ring (ring_of_integers(
                                    subfield_generated (k:A ring) {}))
                        {ring_of_int (k:A ring) n | &q divides n}) a}) o
                adic_completion_ring_hom (ring_of_integers(
                            subfield_generated (k:A ring) {}))
                {ring_of_int (k:A ring) n | &q divides n}
                (ring_of_int (k:A ring)))))` THEN
      SIMP_TAC[finite_extension; field_extension;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `{x | integral_element (padic_integer_ring q,(
                       fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))))
         (((fraction_field_map ((adic_completion_ring (ring_of_integers(
                                    subfield_generated (k:A ring) {}))
                        {ring_of_int (k:A ring) n | &q divides n}),(
                        fraction_ring (adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})))
            (ring_fractionate (adic_completion_ring (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}) {a |
                   ring_regular (adic_completion_ring (ring_of_integers(
                                     subfield_generated (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n}) a})
            (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) (P:A->bool))) (
                  (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))
                   {a | ring_regular (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
                  adic_completion_ring_hom (ring_of_integers (k:A ring))
                  (P:A->bool) (I:A->A))) o (fraction_field_map
                 (padic_integer_ring q,padic_number_field q)
                 (padic_integer_inclusion q) (fraction_ring (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                 ((ring_fractionate (adic_completion_ring (
                                 ring_of_integers(subfield_generated
                                     (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n})
                   {a | ring_regular (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}) a}) o
                  adic_completion_ring_hom (ring_of_integers(
                              subfield_generated (k:A ring) {}))
                  {ring_of_int (k:A ring) n | &q divides n}
                  (ring_of_int (k:A ring))))) o padic_integer_inclusion q)
         x} SUBSET (IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))
               {a | ring_regular (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool)) a})
         (ring_carrier
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))))
     ` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC
    `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN EXISTS_TAC
      `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (P:A->bool)))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`(padic_integer_ring q)`; `(fraction_ring(
                              adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                    `; `((fraction_field_map ((adic_completion_ring
                                      (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                      {ring_of_int (k:A ring) n | &q
                                       divides n}),(fraction_ring
                                      (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                          (ring_fractionate (adic_completion_ring
                                 (ring_of_integers(subfield_generated
                                        (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n})
                           {a | ring_regular (adic_completion_ring
                                  (ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                                  {ring_of_int (k:A ring) n | &q divides n})
                            a}) (fraction_ring(adic_completion_ring
                                      (ring_of_integers (k:A ring))
                                      (P:A->bool))) ((ring_fractionate
                                      (adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                       (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                adic_completion_ring_hom
                                (ring_of_integers (k:A ring)) (P:A->bool)
                                (I:A->A))) o (fraction_field_map
                              (padic_integer_ring q,padic_number_field q)
                              (padic_integer_inclusion q) (fraction_ring
                                    (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                              ((ring_fractionate (adic_completion_ring
                                      (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                      {ring_of_int (k:A ring) n | &q
                                       divides n}) {a | ring_regular
                                      (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                               o adic_completion_ring_hom (
                                       ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n}
                               (ring_of_int (k:A ring))))) o
                  (padic_integer_inclusion q)`]
            INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated (fraction_ring(
                        adic_completion_ring (ring_of_integers (k:A ring))
                        (P:A->bool))) (IMAGE (ring_fractionate (
                              adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool))
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers (k:A ring)) (P:A->bool))
                         a}) (ring_carrier (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))))
      = (IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))
               {a | ring_regular (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool)) a})
         (ring_carrier
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))))
        ` SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`q:num`; `(fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`;
               `((fraction_field_map ((adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}),(
                              fraction_ring (adic_completion_ring
                                    (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                    {ring_of_int (k:A ring) n | &q divides
                                     n}))) (ring_fractionate (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})
                         a}) (fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                  ((ring_fractionate (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool))
                    {a | ring_regular (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)) a})
                   o adic_completion_ring_hom
                   (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A))) o
                 (fraction_field_map
                  (padic_integer_ring q,padic_number_field q)
                  (padic_integer_inclusion q) (fraction_ring (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}))
                  ((ring_fractionate (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n})
                    {a | ring_regular (adic_completion_ring (
                                   ring_of_integers(subfield_generated
                                       (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}) a})
                   o adic_completion_ring_hom (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}
                   (ring_of_int (k:A ring)))))`]
         PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (
                CONJUNCTS_THEN2 (K ALL_TAC)
                (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  (SUBGOAL_THEN `ring_carrier(subring_generated (fraction_ring(
                     adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool))) {x | integral_element (
                     padic_integer_ring q,(fraction_ring(
                                 adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool))))
               (((fraction_field_map ((adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}),(
                              fraction_ring (adic_completion_ring
                                    (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                    {ring_of_int (k:A ring) n | &q divides
                                     n}))) (ring_fractionate (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})
                         a}) (fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                  ((ring_fractionate (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool))
                    {a | ring_regular (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)) a})
                   o adic_completion_ring_hom
                   (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A))) o
                 (fraction_field_map
                  (padic_integer_ring q,padic_number_field q)
                  (padic_integer_inclusion q) (fraction_ring (
                              adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}))
                  ((ring_fractionate (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n})
                    {a | ring_regular (adic_completion_ring (
                                   ring_of_integers(subfield_generated
                                       (k:A ring) {}))
                           {ring_of_int (k:A ring) n | &q divides n}) a})
                   o adic_completion_ring_hom (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}
                   (ring_of_int (k:A ring))))) o padic_integer_inclusion q)
               x}) = {x | integral_element (padic_integer_ring q,(
                     fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))))
         (((fraction_field_map ((adic_completion_ring (ring_of_integers(
                                    subfield_generated (k:A ring) {}))
                        {ring_of_int (k:A ring) n | &q divides n}),(
                        fraction_ring (adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})))
            (ring_fractionate (adic_completion_ring (ring_of_integers(
                               subfield_generated (k:A ring) {}))
                   {ring_of_int (k:A ring) n | &q divides n}) {a |
                   ring_regular (adic_completion_ring (ring_of_integers(
                                     subfield_generated (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n}) a})
            (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) (P:A->bool))) (
                  (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))
                   {a | ring_regular (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
                  adic_completion_ring_hom (ring_of_integers (k:A ring))
                  (P:A->bool) (I:A->A))) o (fraction_field_map
                 (padic_integer_ring q,padic_number_field q)
                 (padic_integer_inclusion q) (fraction_ring (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                 ((ring_fractionate (adic_completion_ring (
                                 ring_of_integers(subfield_generated
                                     (k:A ring) {}))
                         {ring_of_int (k:A ring) n | &q divides n})
                   {a | ring_regular (adic_completion_ring (
                                  ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                          {ring_of_int (k:A ring) n | &q divides n}) a}) o
                  adic_completion_ring_hom (ring_of_integers(
                              subfield_generated (k:A ring) {}))
                  {ring_of_int (k:A ring) n | &q divides n}
                  (ring_of_int (k:A ring))))) o padic_integer_inclusion q)
         x}` ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MP_TAC(ISPECL [`(padic_integer_ring q)`; `(fraction_ring(
                             adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))`;
                 `((fraction_field_map ((adic_completion_ring (
                                      ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                {ring_of_int (k:A ring) n | &q divides n})
                            ,(fraction_ring (adic_completion_ring
                                    (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                    {ring_of_int (k:A ring) n | &q divides
                                     n}))) (ring_fractionate (
                                adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                                {ring_of_int (k:A ring) n | &q divides n})
                          {a | ring_regular (adic_completion_ring
                                 (ring_of_integers(subfield_generated
                                        (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n})
                           a}) (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) (P:A->bool)))
                    ((ring_fractionate (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))
                      {a | ring_regular (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     o adic_completion_ring_hom
                     (ring_of_integers (k:A ring)) (P:A->bool) (I:A->A)))
                   o (fraction_field_map
                      (padic_integer_ring q,padic_number_field q)
                      (padic_integer_inclusion q) (fraction_ring
                            (adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                      ((ring_fractionate (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})
                         a}) o adic_completion_ring_hom (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n}
                       (ring_of_int (k:A ring))))) o
                 (padic_integer_inclusion q)`] INTEGRAL_CLOSURE_SUBRING)
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~((IMAGE (ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
               (ring_carrier (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool)))) =
         ring_carrier (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))`
   ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `DVR
    (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))` THEN
    REWRITE_TAC[DVR] THEN
    MATCH_MP_TAC(TAUT `c ==> ~(a /\ b /\ ~c)`) THEN
    MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool))`; `(fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))`]
           ISOMORPHIC_RING_FIELDNESS) THEN
    MATCH_MP_TAC(TAUT `a /\ c ==> (a ==> (b <=> c)) ==> b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[isomorphic_ring] THEN EXISTS_TAC `(ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring))
             (P:A->bool)) {a | ring_regular (adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)) a})`
      THEN
      MP_TAC(ISPECL [`(ring_fractionate (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))
                       {a | ring_regular (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     `; `(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`]
             RING_ISOMORPHISM_ONTO_IMAGE) THEN
      ASM_REWRITE_TAC[ring_image; SUBRING_GENERATED_RING_CARRIER] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[field_of_fractions];
      ASM_SMT_TAC[field_of_fractions]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`subring_generated (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))
               {x | integral_element (padic_integer_ring q,(fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool)))) (((fraction_field_map
                                  ((adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}),(
                                         fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                                  (ring_fractionate (adic_completion_ring
                                         (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                   {a | ring_regular (adic_completion_ring
                                          (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                  (fraction_ring(adic_completion_ring
                                         (ring_of_integers (k:A ring))
                                         (P:A->bool))) ((ring_fractionate
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                        adic_completion_ring_hom
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool) (I:A->A))) o
                            (fraction_field_map
                             (padic_integer_ring q,padic_number_field q)
                             (padic_integer_inclusion q) (fraction_ring
                                   (adic_completion_ring (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                             ((ring_fractionate (adic_completion_ring
                                     (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                     {ring_of_int (k:A ring) n | &q
                                      divides n}) {a | ring_regular
                                     (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                              o adic_completion_ring_hom (ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}
                              (ring_of_int (k:A ring))))) o
                      padic_integer_inclusion q) x}`; `(fraction_ring(
                           adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`;
               `I:((num->A->bool)#(num->A->bool)->bool)->(
                     (num->A->bool)#(num->A->bool)->bool)`; `(IMAGE
                     (ring_fractionate (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))
                      {a | ring_regular (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     (ring_carrier (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))))`]
         DVR_VALUATION_SUBRING_OVERRING) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(ACCEPT_TAC o SYM)));;

let NUMBER_FIELD_COMPLETION_PADIC_UNIFORMIZER = prove
 (`!k:A ring P q t.
     number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\
     prime q /\ ring_of_num k q IN P /\
     t IN P /\ ~(t = ring_0 k) /\
     ideal_valuation (ring_of_integers k) P
       (ideal_generated (ring_of_integers k) {t}) = 1
     ==> ((ring_fractionate (adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool)) {a |
                 ring_regular (adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool)) a})
          (adic_completion_ring_map (ring_of_integers (k:A ring))
           (P:A->bool) t)) IN ring_carrier (subring_generated (
                   fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))
             {x | integral_element (padic_integer_ring q,(fraction_ring(
                                adic_completion_ring
                                (ring_of_integers (k:A ring)) (P:A->bool))))
              (((fraction_field_map ((adic_completion_ring (
                                     ring_of_integers(subfield_generated
                                         (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}),(
                             fraction_ring (adic_completion_ring
                                   (ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                                   {ring_of_int (k:A ring) n | &q divides
                                    n}))) (ring_fractionate (
                             adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n})
                       {a | ring_regular (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n}) a})
                 (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)))
                 ((ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))
                   {a | ring_regular (adic_completion_ring
                          (ring_of_integers (k:A ring)) (P:A->bool)) a}) o
                  adic_completion_ring_hom (ring_of_integers (k:A ring))
                  (P:A->bool) (I:A->A))) o (fraction_field_map
                      (padic_integer_ring q,padic_number_field q)
                      (padic_integer_inclusion q) (fraction_ring
                            (adic_completion_ring (ring_of_integers(
                                         subfield_generated (k:A ring) {}))
                             {ring_of_int (k:A ring) n | &q divides n}))
                      ((ring_fractionate (adic_completion_ring (
                                    ring_of_integers(subfield_generated
                                          (k:A ring) {}))
                              {ring_of_int (k:A ring) n | &q divides n})
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers(subfield_generated
                                      (k:A ring) {}))
                               {ring_of_int (k:A ring) n | &q divides n})
                         a}) o adic_completion_ring_hom (ring_of_integers(
                                   subfield_generated (k:A ring) {}))
                       {ring_of_int (k:A ring) n | &q divides n}
                       (ring_of_int (k:A ring))))) o
               padic_integer_inclusion q) x}) /\
         maximal_ideal (subring_generated (fraction_ring(
                             adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))
                 {x | integral_element (padic_integer_ring q,(
                                fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring))
                                    (P:A->bool)))) (((fraction_field_map
                                    ((adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}),(
                                          fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                                    (ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                     {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                    (fraction_ring(adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))) ((ring_fractionate
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                          adic_completion_ring_hom
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool) (I:A->A))) o
                              (fraction_field_map
                               (padic_integer_ring q,padic_number_field q)
                               (padic_integer_inclusion q) (fraction_ring
                                     (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                               ((ring_fractionate (adic_completion_ring
                                       (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                 {a | ring_regular (adic_completion_ring
                                        (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                o adic_completion_ring_hom (
                                        ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                                {ring_of_int (k:A ring) n | &q divides n}
                                (ring_of_int (k:A ring))))) o
                        padic_integer_inclusion q) x}) (ideal_generated
                 (subring_generated (fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                  {x | integral_element (padic_integer_ring q,(
                               fraction_ring(adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool)))) (((fraction_field_map
                                     ((adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}),(
                                          fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                                     (ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                      {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                     (fraction_ring(adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))) ((ring_fractionate
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                          adic_completion_ring_hom
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool) (I:A->A))) o
                               (fraction_field_map (padic_integer_ring
                                      q,padic_number_field q)
                                (padic_integer_inclusion q) (fraction_ring
                                      (adic_completion_ring (
                                            ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                                ((ring_fractionate (adic_completion_ring
                                        (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                  {a | ring_regular (adic_completion_ring
                                         (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                 o adic_completion_ring_hom (
                                         ring_of_integers(
                                          subfield_generated (k:A ring) {}))
                                 {ring_of_int (k:A ring) n | &q divides n}
                                 (ring_of_int (k:A ring))))) o
                         padic_integer_inclusion q) x}) {((
                                   ring_fractionate (adic_completion_ring
                                         (ring_of_integers (k:A ring))
                                         (P:A->bool)) {a | ring_regular
                                         (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) (
                                   adic_completion_ring_map
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool) t))}) /\
         CARD(ring_carrier(quotient_ring (subring_generated (fraction_ring(
                                      adic_completion_ring
                                      (ring_of_integers (k:A ring))
                                      (P:A->bool))) {x | integral_element
                                (padic_integer_ring q,(fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)))) (((
                                          fraction_field_map ((
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}),(
                                          fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                                          (ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                          {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                          (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))) ((ring_fractionate
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                          adic_completion_ring_hom
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool) (I:A->A))) o
                                          (fraction_field_map (
                                          padic_integer_ring
                                          q,padic_number_field q)
                                          (padic_integer_inclusion q)
                                          (fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                                          ((ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                          {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                          o adic_completion_ring_hom
                                          (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}
                                          (ring_of_int (k:A ring))))) o
                                      padic_integer_inclusion q) x})
                    (ideal_generated (subring_generated (fraction_ring(
                                       adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                       (P:A->bool))) {x | integral_element
                                 (padic_integer_ring q,(fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)))) (((
                                          fraction_field_map ((
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}),(
                                          fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})))
                                          (ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                          {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                          (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))) ((ring_fractionate
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) o
                                          adic_completion_ring_hom
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool) (I:A->A))) o
                                          (fraction_field_map (
                                          padic_integer_ring
                                          q,padic_number_field q)
                                          (padic_integer_inclusion q)
                                          (fraction_ring (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}))
                                          ((ring_fractionate (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n})
                                          {a | ring_regular (
                                          adic_completion_ring (
                                          ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}) a})
                                          o adic_completion_ring_hom
                                          (ring_of_integers(
                                          subfield_generated (k:A ring)
                                          {})) {ring_of_int
                                          (k:A ring) n | &q divides n}
                                          (ring_of_int (k:A ring))))) o
                                       padic_integer_inclusion q) x})
                     {((ring_fractionate (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool))
                        {a | ring_regular (adic_completion_ring
                               (ring_of_integers (k:A ring)) (P:A->bool))
                         a}) (adic_completion_ring_map
                             (ring_of_integers (k:A ring)) (P:A->bool) t))})))
           =
         CARD(ring_carrier(quotient_ring (ring_of_integers k) P))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `q:num`]
         NUMBER_FIELD_COMPLETION_PADIC_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring)) /\ (t:A) IN
   ring_carrier (ring_of_integers (k:A ring))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `P:A->bool`]
         DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `ring_isomorphism((adic_completion_ring
               (ring_of_integers (k:A ring)) (P:A->bool)),(
               subring_generated (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))
               (IMAGE (ring_fractionate (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))
                      {a | ring_regular (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)) a})
                (ring_carrier (adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))))))
   (ring_fractionate
    (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
    {a | ring_regular
     (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)) a})`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
                  `; `(adic_completion_ring (ring_of_integers (k:A ring))
                      (P:A->bool))`; `(fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)))`]
          RING_ISOMORPHISM_ONTO_IMAGE) THEN
    REWRITE_TAC[ring_image] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `(adic_completion_ring (ring_of_integers (k:A ring))
                 (P:A->bool))` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR_IMP_DEDEKIND;
            field_of_fractions];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ideal_generated
   (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
   {(adic_completion_ring_map (ring_of_integers (k:A ring)) (P:A->bool) t)}
   = (ideal_generated
      (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
      (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring))
             (P:A->bool)) P))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `P:A->bool`; `t:A`]
          DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
           [`(ring_of_integers (k:A ring))`; `P:A->bool`; `t:A`; `2`]
           DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(adic_completion_ring_map (ring_of_integers (k:A ring)) (P:A->bool) t)
   IN ring_carrier
   (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
    `(ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
            PRIME_IMP_RING_IDEAL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ideal_generated (subring_generated (fraction_ring(
                     adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool))) (IMAGE (ring_fractionate (
                           adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
               (ring_carrier (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool)))))
   {((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
      {a | ring_regular
       (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)) a})
     (adic_completion_ring_map (ring_of_integers (k:A ring)) (P:A->bool) t))}
   = IMAGE (ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
         {a | ring_regular
          (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
          a}) (ideal_generated
         (adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))
         (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring))
                (P:A->bool)) P))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
                lhs(concl th) = `ideal_generated (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))
                {(adic_completion_ring_map (ring_of_integers (k:A ring))
                  (P:A->bool) t)}`)) THEN
    REWRITE_TAC[GSYM(SET_RULE `IMAGE (f:B->C) {x} = {f x}`)] THEN
    MATCH_MP_TAC IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM] THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; SING_SUBSET; EMPTY_SUBSET];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
    `(adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool))`
    THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
                     (P:A->bool))`; `(subring_generated (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool))) (IMAGE (ring_fractionate
                                  (adic_completion_ring
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool)) {a | ring_regular
                                        (adic_completion_ring
                                         (ring_of_integers (k:A ring))
                                         (P:A->bool)) a}) (ring_carrier
                                  (adic_completion_ring
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool)))))`; `(ring_fractionate
                      (adic_completion_ring (ring_of_integers (k:A ring))
                       (P:A->bool)) {a | ring_regular (
                                  adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool)) a})`; `(ideal_generated
                      (adic_completion_ring (ring_of_integers (k:A ring))
                       (P:A->bool)) (IMAGE (adic_completion_ring_map
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool)) P))`]
          MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
                    (P:A->bool))`; `(subring_generated (fraction_ring(
                                 adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                     (IMAGE (ring_fractionate (adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool)) {a | ring_regular
                                  (adic_completion_ring
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool)) a}) (ring_carrier
                            (adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))))
                 `; `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
                 `; `(ideal_generated (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     (IMAGE (adic_completion_ring_map
                            (ring_of_integers (k:A ring)) (P:A->bool)) P))
                 `] RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((num->A->bool)->bool)->(
                ((num->A->bool)#(num->A->bool)->bool)->bool)`
          (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `P:A->bool`]
         DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    MATCH_MP_TAC ISOMORPHIC_RING_CARD_EQ THEN
    MATCH_MP_TAC(ISPECL [`quotient_ring (subring_generated (fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers (k:A ring))
                                    (P:A->bool))) (IMAGE (ring_fractionate
                                    (adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool)) {a | ring_regular
                                          (adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)) a}) (ring_carrier
                                    (adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool))))) (IMAGE (
                              ring_fractionate (adic_completion_ring
                                    (ring_of_integers (k:A ring))
                                    (P:A->bool)) {a | ring_regular
                                    (adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool)) a}) (ideal_generated
                              (adic_completion_ring
                               (ring_of_integers (k:A ring)) (P:A->bool))
                              (IMAGE (adic_completion_ring_map
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool)) P)))`; `quotient_ring
                  (adic_completion_ring (ring_of_integers (k:A ring))
                   (P:A->bool)) (ideal_generated (adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool))
                        (IMAGE (adic_completion_ring_map
                               (ring_of_integers (k:A ring)) (P:A->bool))
                         P))`; `quotient_ring
                  (ring_of_integers (k:A ring)) P`] ISOMORPHIC_RING_TRANS)
      THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_RING_SYM] THEN REWRITE_TAC[isomorphic_ring] THEN
    EXISTS_TAC `g:((num->A->bool)->bool)->(
            ((num->A->bool)#(num->A->bool)->bool)->bool)` THEN
    FIRST_ASSUM ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The restriction map of the absolute Galois group of K_P to the            *)
(* decomposition group. An element of a Galois group is transported along an *)
(* isomorphism of extensions; for g in G_{K_P} the restriction of g to the   *)
(* image of L_W, transported back to L_W, is the completion of a unique f in *)
(* D_W, and g |-> f is a homomorphism, continuous for the Krull topology and *)
(* the discrete topology on D_W.                                             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GALOIS_DECOMPOSITION_RESTRICTION = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        algebraically_closed_field c /\
        ring_monomorphism(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) W),c) ph /\
        algebraic_extension(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P),c)
          (ph o adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W)
        ==>
          (!g. g IN
           group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                    (ring_of_integers k) P),c)
                         (ph o adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h P W))
                 ==> ?!f. f IN group_carrier(decomposition_group(k,l) h W) /\
                          !y. y IN
                            ring_carrier(fraction_ring(adic_completion_ring
                                                       (ring_of_integers l) W))
                              ==> ph(adic_completion_field_hom
                                       (ring_of_integers l,ring_of_integers l)
                                       f W W y) = g(ph y)) /\
            group_homomorphism(galois_group(fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P),c)
                               (ph o adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W),
                               decomposition_group(k,l) h W)
              (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) W)) ==>
               ph(adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) = g(ph y)) /\
            continuous_map(krull_topology(fraction_ring(adic_completion_ring
                                                        (ring_of_integers k) P),
                                          c) (ph o adic_completion_field_hom
                                              (ring_of_integers k,
                                               ring_of_integers l) h P W),
                           discrete_topology
                             (group_carrier (decomposition_group (k,l) h W)))
              (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) W)) ==>
               ph(adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) = g(ph y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                         (W:B->bool))) /\
    ~(CARD(group_carrier(decomposition_group(k,l) h W)) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
           NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `group_carrier(decomposition_group((k:A ring),(l:B ring))
                                (h:A->B) (W:B->bool)) subgroup_of
                  galois_group(k,l) h`
    ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group((k:A ring),
                                                           (l:B ring)) (h:A->B)
                                       (W:B->bool)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET; FINITE_GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                         (W:B->bool))` THEN REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(fraction_ring(adic_completion_ring
                                   (ring_of_integers (k:A ring)) (P:A->bool)),
                     fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring)) (W:B->bool)))
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (P:A->bool) (W:B->bool)) /\
    galois_extension(fraction_ring(adic_completion_ring (ring_of_integers k) P),
                     fraction_ring(adic_completion_ring (ring_of_integers l) W))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P W)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_isomorphism" with Failure _ -> false)) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                      (h:A->B) (P:A->bool) (W:B->bool)`;
                     `fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring)) (P:A->bool))`;
                     `fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) (W:B->bool))`]
             EXTENSION_DEGREE_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD] THEN
      ASM_SMT_TAC[CARD_EQ_CARD; CARD_EQ_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                        (P:A->bool))) /\
    field(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                        (W:B->bool))) /\ field(c:C ring) /\
    ring_monomorphism(fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring)) (P:A->bool)),
                      c:C ring) (ph o adic_completion_field_hom
                                 (ring_of_integers (k:A ring),ring_of_integers
                                  (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(fraction_ring(adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(fraction_ring(adic_completion_ring
                                               (ring_of_integers (k:A ring))
                                               (P:A->bool)),c:C ring)
                (ph o adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(fraction_ring(adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))) ==>
    adic_completion_field_hom
    (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
    (P:A->bool) (W:B->bool) x IN
    ring_carrier(fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph:((num->B->bool)#(num->B->bool)->bool)->C)
    (ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool)))) IN
    finite_galois_subfields(fraction_ring(adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)),c:C ring)
    (ph o adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (P:A->bool) (W:B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    MP_TAC(ISPECL [`adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                  adic_completion_field_hom
                  (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                  (h:A->B) (P:A->bool) (W:B->bool)`;
                 `fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) (P:A->bool))`;
                 `c:C ring`; `IMAGE
                              (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                              (ring_carrier(fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (l:B ring))
                                                          (W:B->bool))))`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                 `fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring))
                                (W:B->bool))`; `c:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_TAC `ph':C->(num->B->bool)#(num->B->bool)->bool` o
    GEN_REWRITE_RULE I [ring_isomorphism] o CONJUNCT2) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
   `!f y. f IN group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                             (W:B->bool)) /\ y IN
    ring_carrier(fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))
          ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
                f W W y IN ring_carrier(fraction_ring(adic_completion_ring
                                                      (ring_of_integers l) W))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(f:B->B) IN
                    group_carrier(decomposition_group((k:A ring),(l:B ring))
                                  (h:A->B) (W:B->bool))`) o SPEC `f:B->B`) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool` o
      MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "ring_isomorphisms" with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (k:A ring)) (P:A->bool)),
                                        subfield_generated (c:C ring)
                                        (IMAGE
                        (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                        (ring_carrier (fraction_ring (adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))))) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool)))
        ==> ?f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                   (h:A->B) (W:B->bool)) /\
                !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                    (ring_of_integers
                                                     (l:B ring)) (W:B->bool)))
                    ==> ph(adic_completion_field_hom
                             (ring_of_integers l,ring_of_integers l) f W W y) =
                        t(ph y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                    adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `ph':C->(num->B->bool)#(num->B->bool)->bool`;
                   `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `subfield_generated (c:C ring)
                    (IMAGE (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     (ring_carrier(fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (W:B->bool)))))`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring)) (W:B->bool))`;
                   `t:C->C`] GALOIS_GROUP_TRANSPORT) THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[o_THM] THEN
      X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_isomorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\y. if y IN ring_carrier(fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool)))
          then
            (ph':C->(num->B->bool)#(num->B->bool)->bool) ((t:C->C)
              (((ph:((num->B->bool)#(num->B->bool)->bool)->C))
              y))
          else y`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:B->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o
      C AP_THM `y:(num->B->bool)#(num->B->bool)->bool` o
      check (fun th -> is_eq(concl th) && is_abs(lhs(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(t:C->C) IN
                 group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                          (ring_of_integers
                                                           (k:A ring))
                                                          (P:A->bool)),
                                            subfield_generated (c:C ring)
                                            (IMAGE
                        (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                        (ring_carrier (fraction_ring (adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))))) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool)))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC
               `((ph:((num->B->bool)#(num->B->bool)->bool)->C)) y` o
      MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1 f2. f1 IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                (h:A->B) (W:B->bool)) /\ f2 IN
    group_carrier(decomposition_group(k,l) h W) /\
            (!y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                 (ring_of_integers l) W))
                 ==>
                   ((ph:((num->B->bool)#(num->B->bool)->bool)->C))
                     (adic_completion_field_hom
                          (ring_of_integers l,ring_of_integers l) f1 W W y) =
                     ph(adic_completion_field_hom
                          (ring_of_integers l,ring_of_integers l) f2 W W y))
            ==> f1 = f2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_isomorphism" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> concl th =
             `ring_monomorphism(fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (W:B->bool)),c:C ring)
              ((ph:((num->B->bool)#(num->B->bool)->bool)->C))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (k:A ring)) (P:A->bool)),
                                        (c:C ring)) (ph o
                                                     adic_completion_field_hom
                                                     (ring_of_integers
                                                      (k:A ring),
                                                      ring_of_integers
                                                      (l:B ring)) (h:A->B)
                                                     (P:A->bool) (W:B->bool)))
        ==> ?!f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                    (h:A->B) (W:B->bool)) /\
                 !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring)) (W:B->bool)))
                     ==> ph(adic_completion_field_hom
                              (ring_of_integers l,ring_of_integers l) f W W y) =
                         g(ph y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC
                  `\x. if x IN IMAGE
                   (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                   (ring_carrier(fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               (W:B->bool)))) then (g:C->C) x
                   else x`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                    [group_epimorphism] o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                               "group_epimorphism" with Failure _ ->
                                 false)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `g:C->C` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`f1:B->B`; `f2:B->B`] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                      (ring_of_integers
                                                       (k:A ring)) (P:A->bool)),
                                        (c:C ring)) (ph o
                                                     adic_completion_field_hom
                                                     (ring_of_integers
                                                      (k:A ring),
                                                      ring_of_integers
                                                      (l:B ring)) (h:A->B)
                                                     (P:A->bool) (W:B->bool)))
        ==> (@f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                    (h:A->B) (W:B->bool)) /\ !y. y IN
             ring_carrier(fraction_ring(adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (W:B->bool))) ==>
             ph(adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
                (W:B->bool) (W:B->bool) y) = g(ph y)) IN
          group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                        (W:B->bool)) /\
            !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                (W:B->bool)))
                ==> ph(adic_completion_field_hom
                         (ring_of_integers l,ring_of_integers l)
                         (@f. f IN group_carrier(decomposition_group((k:A ring),
                                                                     (l:B ring))
                                                 (h:A->B) (W:B->bool)) /\
                          !y. y IN
                          ring_carrier(fraction_ring(adic_completion_ring
                                                     (ring_of_integers
                                                      (l:B ring))
                                                     (W:B->bool))) ==>
                          ph(adic_completion_field_hom
                             (ring_of_integers (l:B ring),ring_of_integers
                              (l:B ring)) f (W:B->bool) (W:B->bool) y) =
                          g(ph y)) W W y) = g(ph y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM] o
      C MP (ASSUME `(g:C->C) IN
                    group_carrier (galois_group
                                   (fraction_ring (adic_completion_ring
                                                   (ring_of_integers (k:A ring))
                                                   (P:A->bool)),(c:C ring))
                                   (ph o adic_completion_field_hom
                                    (ring_of_integers (k:A ring),
                                     ring_of_integers (l:B ring)) (h:A->B)
                                    (P:A->bool) (W:B->bool)))`) o
                      SPEC `g:C->C` o
      check (fun th -> try is_uexists(snd(dest_imp(snd(dest_forall(concl th)))))
                       with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul(galois_group(fraction_ring(adic_completion_ring
                                         (ring_of_integers (k:A ring))
                                         (P:A->bool)),(c:C ring))
              (ph o adic_completion_field_hom
               (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
               (h:A->B) (P:A->bool) (W:B->bool))) = (o) /\
    group_mul(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
              (W:B->bool)) = (o)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED; GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1 f2 g1 g2.
        f1 IN group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                            (W:B->bool)) /\ f2 IN
          group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                        (W:B->bool)) /\
        (!y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool)))
             ==> ph(adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f1 W W y) =
                 (g1:C->C)(ph y)) /\
        (!y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (W:B->bool)))
             ==> ph(adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f2 W W y) =
                 (g2:C->C)(ph y))
        ==> f1 o f2 IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                     (h:A->B) (W:B->bool)) /\
            !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                (ring_of_integers (l:B ring))
                                                (W:B->bool)))
                ==> ph(adic_completion_field_hom
                         (ring_of_integers l,ring_of_integers l)
                           (f1 o f2) W W y) =
                    (g1 o g2)(ph y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_mul(decomposition_group((k:A ring),(l:B ring))
                              (h:A->B) (W:B->bool)) = (o)`)) THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o BETA_RULE o
      C AP_THM `y:(num->B->bool)#(num->B->bool)->bool` o
      C MP (ASSUME `(f2:B->B) IN
                    group_carrier(decomposition_group((k:A ring),(l:B ring))
                                  (h:A->B) (W:B->bool))`) o SPEC `f2:B->B` o
      C MP (ASSUME `(f1:B->B) IN
                    group_carrier(decomposition_group((k:A ring),(l:B ring))
                                  (h:A->B) (W:B->bool))`) o SPEC `f1:B->B` o
      check (fun th -> try let _,b = dest_forall(concl th) in
                           let _,b2 = dest_imp b in
                           let _,b3 = dest_forall b2 in
                           let _,e = dest_imp b3 in
                           is_eq e && is_abs(lhs e)
                       with Failure _ -> false)) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g1:C->C`; `g2:C->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g1:C->C) o (g2:C->C) IN
                  group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                           (ring_of_integers
                                                            (k:A ring))
                                                           (P:A->bool)),
                                             (c:C ring)) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun tm ->
      FIRST_ASSUM(MP_TAC o C MP (ASSUME (vsubst [tm,`g:C->C`]
                                  `(g:C->C) IN
                                   group_carrier (galois_group
                                                  (fraction_ring
                                                   (adic_completion_ring
                                                    (ring_of_integers
                                                     (k:A ring)) (P:A->bool)),
                                                   (c:C ring)) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool)))`)) o SPEC tm o
        check (fun th -> try is_conj(snd(dest_imp(snd(dest_forall(concl th)))))
                         with Failure _ -> false)))
      [`g1:C->C`; `g2:C->C`] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM] o
      C MP (ASSUME `(g1:C->C) o (g2:C->C) IN
                    group_carrier (galois_group
                                   (fraction_ring (adic_completion_ring
                                                   (ring_of_integers (k:A ring))
                                                   (P:A->bool)),(c:C ring))
                                   (ph o adic_completion_field_hom
                                    (ring_of_integers (k:A ring),
                                     ring_of_integers (l:B ring)) (h:A->B)
                                    (P:A->bool) (W:B->bool)))`) o
      SPEC `(g1:C->C) o (g2:C->C)` o
      check (fun th -> try is_uexists(snd(dest_imp(snd(dest_forall(concl th)))))
                       with Failure _ -> false)) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o
        C MP (ASSUME `(g1:C->C) o (g2:C->C) IN
                      group_carrier (galois_group
                                     (fraction_ring (adic_completion_ring
                                                     (ring_of_integers
                                                      (k:A ring)) (P:A->bool)),
                                      (c:C ring)) (ph o
                                                   adic_completion_field_hom
                                                   (ring_of_integers (k:A ring),
                                                    ring_of_integers (l:B ring))
                                                   (h:A->B) (P:A->bool)
                                                   (W:B->bool)))`) o
        SPEC `(g1:C->C) o (g2:C->C)` o
        check (fun th -> try is_conj(snd(dest_imp(snd(dest_forall(concl th)))))
                         with Failure _ -> false));
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(\t. @f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring))
                                (h:A->B) (W:B->bool)) /\
             !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                 (ring_of_integers (l:B ring))
                                                 (W:B->bool)))
                 ==>
                   ((ph:((num->B->bool)#(num->B->bool)->bool)->C))
                     (adic_completion_field_hom
                         (ring_of_integers l,ring_of_integers l) f W W y) =
                     (t:C->C)(ph y)) o
    (\f x. if x IN IMAGE (ph:((num->B->bool)#(num->B->bool)->bool)->C)
     (ring_carrier(fraction_ring(adic_completion_ring
                                 (ring_of_integers (l:B ring)) (W:B->bool))))
     then (f:C->C) x else x)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                    adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool))`; `c:C ring`]
      TOPOLOGICAL_GROUP_KRULL_TOPOLOGY) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
               [topological_group]) THEN
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN ABS_TAC THEN SIMP_TAC[FUN_IN_IMAGE];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
      `discrete_topology
       (group_carrier (galois_group
                       (fraction_ring (adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                       (P:A->bool)),subfield_generated
                        (c:C ring) (IMAGE
                        (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                        (ring_carrier (fraction_ring (adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))))) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool))))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                    TOPSPACE_DISCRETE_TOPOLOGY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP
                (ASSUME `(t:C->C) IN
                         group_carrier (galois_group
                                        (fraction_ring (adic_completion_ring
                                                        (ring_of_integers
                                                         (k:A ring))
                                                        (P:A->bool)),
                                         subfield_generated (c:C ring)
                                         (IMAGE
                        (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                        (ring_carrier (fraction_ring (adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))))) (ph o
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                        (W:B->bool)))`) o
      SPEC `t:C->C`) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The units of L_W as a discrete module over D_W; the image of L_W in c is  *)
(* a finite Galois level of degree |D_W|; the restriction map and ph form a  *)
(* compatible pair, and the map that they induce on H^2(D_W,L_W^x) is a      *)
(* homomorphism into the Brauer group of K_P.                                *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS = prove
 (`!k:A ring l:B ring h W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\
        ~(W = {ring_0 l})
        ==> discrete_group_module integer_ring (decomposition_group(k,l) h W)
             (discrete_topology(group_carrier(decomposition_group(k,l) h W)))
             (unit_group(fraction_ring(adic_completion_ring
                                       (ring_of_integers l) W)),
              \n x. group_zpow
                (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers l) W))) x n)
             (\f y. adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f W W y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                           (W:B->bool))
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f /\
            IMAGE f W = W`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
              ring_automorphism];
    ALL_TAC] THEN
  REWRITE_TAC[discrete_group_module; OPEN_IN_DISCRETE_TOPOLOGY;
              GROUP_STABILIZER_SUBSET_CARRIER] THEN
  MATCH_MP_TAC GROUP_MODULE_UNIT_GROUP_ACTION THEN
  REWRITE_TAC[group_action; CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `g:B->B`; `W:B->bool`; `W:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `g:B->B`; `W:B->bool`; `W:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[ETA_AX; RING_OF_INTEGERS] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

let LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
      (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
      algebraically_closed_field c /\ ring_monomorphism(
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),c)
      ph /\ algebraic_extension(
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c)
      (ph o (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
    ==> finite_extension((fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)),(fraction_ring(
                        adic_completion_ring (ring_of_integers l) W)))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h
       P W) /\
        galois_extension((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),(fraction_ring(
                            adic_completion_ring (ring_of_integers l) W)))
          (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        CARD(group_carrier (decomposition_group(k,l) h W)) =
            extension_degree((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),(fraction_ring(
                            adic_completion_ring (ring_of_integers l) W)))
          (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        ring_char
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) = 0
          /\
        galois_extension((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),c) (ph o (
                      adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h P W)) /\
        (IMAGE (ph:((num->B->bool)#(num->B->bool)->bool)->C) (ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers l) W))))
          IN finite_galois_subfields((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),c) (ph o (
                      adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h P W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                         (W:B->bool))) /\
    ~(CARD(group_carrier(decomposition_group(k,l) h W)) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
           NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `group_carrier(decomposition_group((k:A ring),(l:B ring))
                                (h:A->B) (W:B->bool)) subgroup_of
                  galois_group(k,l) h`
    ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group((k:A ring),
                                                           (l:B ring)) (h:A->B)
                                       (W:B->bool)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET; FINITE_GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                         (W:B->bool))` THEN REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(fraction_ring(adic_completion_ring
                                   (ring_of_integers (k:A ring)) (P:A->bool)),
                     fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring)) (W:B->bool)))
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (P:A->bool) (W:B->bool)) /\
    galois_extension(fraction_ring(adic_completion_ring (ring_of_integers k) P),
                     fraction_ring(adic_completion_ring (ring_of_integers l) W))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P W)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_isomorphism" with Failure _ -> false)) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                      (h:A->B) (P:A->bool) (W:B->bool)`;
                     `fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring)) (P:A->bool))`;
                     `fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) (W:B->bool))`]
             EXTENSION_DEGREE_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD] THEN
      ASM_SMT_TAC[CARD_EQ_CARD; CARD_EQ_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                        (P:A->bool))) /\
    field(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                        (W:B->bool))) /\ field(c:C ring) /\
    ring_monomorphism(fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring)) (P:A->bool)),
                      c:C ring) (ph o adic_completion_field_hom
                                 (ring_of_integers (k:A ring),ring_of_integers
                                  (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(fraction_ring(adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(fraction_ring(adic_completion_ring
                                               (ring_of_integers (k:A ring))
                                               (P:A->bool)),c:C ring)
                (ph o adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(fraction_ring(adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))) ==>
    adic_completion_field_hom
    (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
    (P:A->bool) (W:B->bool) x IN
    ring_carrier(fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph:((num->B->bool)#(num->B->bool)->bool)->C)
    (ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool)))) IN
    finite_galois_subfields(fraction_ring(adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool)),c:C ring)
    (ph o adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (P:A->bool) (W:B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    MP_TAC(ISPECL [`adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                    (h:A->B) (P:A->bool) (W:B->bool)`;
                   `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) (P:A->bool))`;
                   `fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))`; `c:C ring`]
      GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_isomorphism" with Failure _ -> false)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  ASM_SIMP_TAC[GSYM GALOIS_EXTENSION_EQ_CARD] THEN DISCH_TAC THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]);;

let LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_HOMOMORPHISM = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
      (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
      algebraically_closed_field c /\ ring_monomorphism(
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),c)
      ph /\ algebraic_extension(
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c)
      (ph o (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
    ==> module_homomorphism integer_ring ((group_cohomology
                  (decomposition_group(k,l) h W) (unit_group (
                                fraction_ring(adic_completion_ring
                                    (ring_of_integers l) W)),\n x.
                        group_zpow (unit_group (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers l) W))) x n)
                  (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y) 2),
            group_continuous_cohomology (galois_group((fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers k) P)),c)
                  (ph o (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers l) h P W)))
            (krull_topology((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                   (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h P W)))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2) (group_continuous_compatible_cohomology_map (galois_group(
                        (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                        (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers l) h P W)))
            (krull_topology((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                   (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h P W)))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2 (\g. @f. f IN group_carrier (decomposition_group(k,l) h W)
               /\ !y. y IN ring_carrier (fraction_ring(
                           adic_completion_ring (ring_of_integers l) W))
               ==> ph(adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y) =
               g(ph y)) ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c:C ring`;
               `ph:((num->B->bool)#(num->B->bool)->bool)->C`]
         LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c:C ring`;
               `ph:((num->B->bool)#(num->B->bool)->bool)->C`]
         LOCAL_GALOIS_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rho1")
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C) o
               (adic_completion_field_hom
                (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                (h:A->B) (P:A->bool) (W:B->bool))`; `(fraction_ring(
                           adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`;
               `c:C ring`; `(IMAGE
                     (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     (ring_carrier (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool)))))`]
         GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
         NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  ABBREV_TAC `rho = (\g. @f. f IN group_carrier
          (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) /\ !y.
          y IN ring_carrier (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))) ==>
          (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
                f (W:B->bool) (W:B->bool) y) = g(ph y))` THEN
  SUBGOAL_THEN `!g. g IN group_carrier (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))) ==>
    (rho:(C->C)->B->B) g IN group_carrier
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) /\ !y. y IN
    ring_carrier (fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring)) (W:B->bool))) ==>
    (ph:((num->B->bool)#(num->B->bool)->bool)->C) (
          adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
          (rho g) (W:B->bool) (W:B->bool) y) = (g:C->C) (ph y)`
    (LABEL_TAC "rho0") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN EXPAND_TAC "rho" THEN CONV_TAC
    SELECT_CONV THEN
    USE_THEN "rho1" (MP_TAC o C MP (ASSUME `(g:C->C) IN group_carrier
                  (galois_group((fraction_ring(adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool))),(c:C ring)) (ph o
                         (adic_completion_field_hom (ring_of_integers
                                (k:A ring),ring_of_integers (l:B ring))
                          (h:A->B) (P:A->bool) (W:B->bool))))`) o SPEC
            `g:C->C`) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `field (c:C ring) /\ ring_homomorphism((fraction_ring(
                      adic_completion_ring (ring_of_integers (l:B ring))
                      (W:B->bool))),c:C ring)
    (ph:((num->B->bool)#(num->B->bool)->bool)->C)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
          RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier
          (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_GALOIS_GROUP o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module integer_ring (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (unit_group (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n)
    (\f x. (f:C->C) x) /\ discrete_group_module integer_ring (galois_group(
                (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                      ring)) (ph o (adic_completion_field_hom (
                            ring_of_integers (k:A ring),ring_of_integers
                            (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (krull_topology((fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                 ring)) (ph o (adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))))
    (unit_group (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n)
    (\f x. (f:C->C) x) /\ profinite_group (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (krull_topology((fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                 ring)) (ph o (adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))))` STRIP_ASSUME_TAC
    THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP;
          DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    MP_TAC(ASSUME `galois_extension((fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))
                   ,c:C ring) (
                 (ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                 (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                  (P:A->bool) (W:B->bool)))`) THEN
      SIMP_TAC[galois_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module integer_ring
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (unit_group
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) (W:B->bool))),\n x.
          group_zpow (unit_group (fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)))) x
          n) (\f y. adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
          (W:B->bool) (W:B->bool) y) /\ discrete_group_module integer_ring
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (
            discrete_topology(group_carrier
                (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))))
    (unit_group (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) (W:B->bool))),\n x.
     group_zpow (unit_group (fraction_ring(adic_completion_ring
                       (ring_of_integers (l:B ring)) (W:B->bool)))) x n)
    (\f y. adic_completion_field_hom
     (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
     (W:B->bool) (W:B->bool) y) /\ profinite_group
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (
            discrete_topology(group_carrier
                (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))))
    /\ module_homomorphism integer_ring ((unit_group (fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool))),\n
                x. group_zpow (unit_group (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool)))) x n),(unit_group
                (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n))
    (ph:((num->B->bool)#(num->B->bool)->bool)->C)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
          DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[discrete_group_module] THEN DISCH_TAC
      THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GROUP_FINITE_DISCRETE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_UNIT_GROUP_MODULE THEN FIRST_ASSUM
        ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g x. g IN group_carrier (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))) /\
    x IN group_carrier(unit_group (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool)))) ==>
    (ph:((num->B->bool)#(num->B->bool)->bool)->C) (
          adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
          ((rho:(C->C)->B->B) g) (W:B->bool) (W:B->bool) x) = (g:C->C)
    (ph x)` (LABEL_TAC "cmp3") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rho0" (MATCH_MP_TAC o CONJUNCT2 o C MP (ASSUME `(g:C->C) IN
                  group_carrier (galois_group((fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))),(c:C ring))
                        (ph o (adic_completion_field_hom (ring_of_integers
                                     (k:A ring),ring_of_integers
                                     (l:B ring)) (h:A->B) (P:A->bool)
                               (W:B->bool))))`) o SPEC `g:C->C`) THEN
    UNDISCH_TAC `(x:(num->B->bool)#(num->B->bool)->bool) IN group_carrier(
            unit_group (fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool))))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))`;
               `(unit_group (fraction_ring(adic_completion_ring
                             (ring_of_integers (l:B ring)) (W:B->bool)))
                   ,\n x. group_zpow (unit_group (fraction_ring(
                                   adic_completion_ring
                                   (ring_of_integers (l:B ring))
                                   (W:B->bool)))) x n)`; `(\f y.
                     adic_completion_field_hom (ring_of_integers
                           (l:B ring),ring_of_integers (l:B ring)) f
                     (W:B->bool) (W:B->bool) y)`; `2:num`]
         GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))`;
               `(discrete_topology(group_carrier (
                             decomposition_group(k,(l:B ring)) (h:A->B)
                             (W:B->bool))))`; `(galois_group((
                                   fraction_ring(adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                       (P:A->bool))),(c:C ring))
                     (ph o (adic_completion_field_hom (ring_of_integers
                                  (k:A ring),ring_of_integers (l:B ring))
                            (h:A->B) (P:A->bool) (W:B->bool))))`;
               `(krull_topology((fraction_ring(adic_completion_ring
                                   (ring_of_integers (k:A ring))
                                   (P:A->bool))),(c:C ring)) (ph o
                       (adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool))))`; `(unit_group
                     (fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool))),\n
                     x. group_zpow (unit_group (fraction_ring(
                                       adic_completion_ring
                                       (ring_of_integers (l:B ring))
                                       (W:B->bool)))) x n)`; `(\f y.
                     adic_completion_field_hom (ring_of_integers
                           (l:B ring),ring_of_integers (l:B ring)) f
                     (W:B->bool) (W:B->bool) y)`; `(unit_group
                     (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x
                     n)`; `\f x. (f:C->C) x`; `(rho:(C->C)->B->B)`;
               `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`; `2:num`]
         GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

let LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_PAIR = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
      (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
      algebraically_closed_field c /\ ring_monomorphism(
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),c)
      ph /\ algebraic_extension(
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c)
      (ph o (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
    ==> profinite_group (galois_group((fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                    ,c) ((ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                  (adic_completion_field_hom (ring_of_integers
                         (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                   (P:A->bool) (W:B->bool)))) (krull_topology((
                        fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) (P:A->bool)))
                    ,c) ((ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                  (adic_completion_field_hom (ring_of_integers
                         (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                   (P:A->bool) (W:B->bool)))) /\
        discrete_group_module integer_ring (galois_group((fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool))),c) (
                      (ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                      (adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l:B ring))
                       (h:A->B) (P:A->bool) (W:B->bool)))) (krull_topology(
                      (fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))),c)
                ((ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                 (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                  (P:A->bool) (W:B->bool))))
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
          /\
        profinite_group
          (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))
          (discrete_topology(group_carrier (
                       decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool)))) /\
        discrete_group_module integer_ring
          (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))
          (discrete_topology(group_carrier (
                       decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool)))) (unit_group (fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool))),\n
                x. group_zpow (unit_group (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool)))) x n) (\f y.
                adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers l) f
                (W:B->bool) W y) /\
        group_homomorphism((galois_group((fraction_ring(
                                        adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))),c) (
                            (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                            o (adic_completion_field_hom (ring_of_integers
                                     (k:A ring),ring_of_integers
                                     (l:B ring)) (h:A->B) (P:A->bool)
                               (W:B->bool)))),(
                      decomposition_group(k:A ring,l:B ring) (h:A->B)
                      (W:B->bool))) (\g. @f. f IN group_carrier
                (decomposition_group(k:A ring,l:B ring) (h:A->B)
                 (W:B->bool)) /\ !y. y IN ring_carrier (fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)))
                ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                      adic_completion_field_hom (ring_of_integers
                            (l:B ring),ring_of_integers (l:B ring)) f
                      (W:B->bool) (W:B->bool) y) =
                g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) /\
        continuous_map((krull_topology((fraction_ring(adic_completion_ring
                                        (ring_of_integers (k:A ring))
                                        (P:A->bool))),c) (
                            (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                            o (adic_completion_field_hom (ring_of_integers
                                     (k:A ring),ring_of_integers
                                     (l:B ring)) (h:A->B) (P:A->bool)
                               (W:B->bool)))),(discrete_topology(
                            group_carrier (
                                  decomposition_group(k:A ring,l:B ring)
                                  (h:A->B) (W:B->bool))))) (\g. @f. f IN
                group_carrier (decomposition_group(k:A ring,l:B ring)
                      (h:A->B) (W:B->bool)) /\ !y. y IN ring_carrier
                (fraction_ring(adic_completion_ring
                       (ring_of_integers (l:B ring)) (W:B->bool))) ==>
                (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                      adic_completion_field_hom (ring_of_integers
                            (l:B ring),ring_of_integers (l:B ring)) f
                      (W:B->bool) (W:B->bool) y) =
                g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) /\
        module_homomorphism integer_ring ((unit_group (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))),\n x. group_zpow
                      (unit_group (fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring))
                                   (W:B->bool)))) x n),(unit_group c,\n x.
                      group_zpow (unit_group c) x n))
          (ph:((num->B->bool)#(num->B->bool)->bool)->C) /\
        (!g x. g IN group_carrier (galois_group((fraction_ring(
                                 adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                       ,c) ((ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     o (adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool)))) /\ x IN
         group_carrier(unit_group (fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))))
               ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                 (adic_completion_field_hom
                  (ring_of_integers (l:B ring),ring_of_integers l)
                  ((\g. @f. f IN group_carrier (
                          decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool)) /\ !y. y IN ring_carrier
                    (fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))) ==>
                    (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                          adic_completion_field_hom (ring_of_integers
                                (l:B ring),ring_of_integers (l:B ring)) f
                          (W:B->bool) (W:B->bool) y) =
                    g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) g)
                  (W:B->bool) W x) =
                 g((ph:((num->B->bool)#(num->B->bool)->bool)->C) x)) /\
        (!g. g IN group_carrier (galois_group((fraction_ring(
                                 adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                       ,c) ((ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     o (adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool))))
             ==> (\g. @f. f IN group_carrier (
                        decomposition_group(k:A ring,l:B ring) (h:A->B)
                        (W:B->bool)) /\ !y. y IN ring_carrier (
                        fraction_ring(adic_completion_ring
                              (ring_of_integers (l:B ring)) (W:B->bool)))
                  ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                        adic_completion_field_hom (ring_of_integers
                              (l:B ring),ring_of_integers (l:B ring)) f
                        (W:B->bool) (W:B->bool) y) =
                  g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) g IN
               group_carrier (decomposition_group(k:A ring,l:B ring)
                     (h:A->B) (W:B->bool)) /\
                 !y. y IN ring_carrier (fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))
                   ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                   (adic_completion_field_hom
                    (ring_of_integers (l:B ring),ring_of_integers l)
                    ((\g. @f. f IN group_carrier (
                            decomposition_group(k:A ring,l:B ring)
                            (h:A->B) (W:B->bool)) /\ !y. y IN ring_carrier
                      (fraction_ring(adic_completion_ring
                             (ring_of_integers (l:B ring)) (W:B->bool)))
                      ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                            adic_completion_field_hom (ring_of_integers
                                  (l:B ring),ring_of_integers (l:B ring))
                            f (W:B->bool) (W:B->bool) y) =
                      g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y))
                     g) (W:B->bool) W y) =
                   g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) /\
        (!g f. g IN group_carrier (galois_group((fraction_ring(
                                 adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                       ,c) ((ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     o (adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool)))) /\ f IN
         group_carrier
         (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)) /\
               (!y. y IN ring_carrier (fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)))
                ==> (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                (adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f
                 (W:B->bool) W y) =
                g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y))
               ==> (\g. @f. f IN group_carrier (
                          decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool)) /\ !y. y IN ring_carrier
                    (fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))) ==>
                    (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                          adic_completion_field_hom (ring_of_integers
                                (l:B ring),ring_of_integers (l:B ring)) f
                          (W:B->bool) (W:B->bool) y) =
                    g((ph:((num->B->bool)#(num->B->bool)->bool)->C) y)) g
                 = f) /\
        (!f y. f IN group_carrier
         (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)) /\
         y IN ring_carrier (fraction_ring(adic_completion_ring
                     (ring_of_integers (l:B ring)) (W:B->bool)))
               ==> adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f
                 (W:B->bool) W y IN ring_carrier (fraction_ring(
                             adic_completion_ring
                             (ring_of_integers (l:B ring)) (W:B->bool)))
                   )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `rho = (\g. @f. f IN group_carrier
          (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) /\ !y.
          y IN ring_carrier (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))) ==>
          (ph:((num->B->bool)#(num->B->bool)->bool)->C)(
                adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
                f (W:B->bool) (W:B->bool) y) = g(ph y))` THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c:C ring`;
               `ph:((num->B->bool)#(num->B->bool)->bool)->C`]
         LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c:C ring`;
               `ph:((num->B->bool)#(num->B->bool)->bool)->C`]
         LOCAL_GALOIS_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rho1")
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`(ph:((num->B->bool)#(num->B->bool)->bool)->C) o
               (adic_completion_field_hom
                (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                (h:A->B) (P:A->bool) (W:B->bool))`; `(fraction_ring(
                           adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`;
               `c:C ring`; `(IMAGE
                     (ph:((num->B->bool)#(num->B->bool)->bool)->C)
                     (ring_carrier (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool)))))`]
         GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
         NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))) ==>
    (rho:(C->C)->B->B) g IN group_carrier
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) /\ !y. y IN
    ring_carrier (fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring)) (W:B->bool))) ==>
    (ph:((num->B->bool)#(num->B->bool)->bool)->C) (
          adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
          (rho g) (W:B->bool) (W:B->bool) y) = (g:C->C) (ph y)`
    (LABEL_TAC "rho0") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN EXPAND_TAC "rho" THEN CONV_TAC
    SELECT_CONV THEN
    USE_THEN "rho1" (MP_TAC o C MP (ASSUME `(g:C->C) IN group_carrier
                  (galois_group((fraction_ring(adic_completion_ring
                                     (ring_of_integers (k:A ring))
                                     (P:A->bool))),(c:C ring)) (ph o
                         (adic_completion_field_hom (ring_of_integers
                                (k:A ring),ring_of_integers (l:B ring))
                          (h:A->B) (P:A->bool) (W:B->bool))))`) o SPEC
            `g:C->C`) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `field (c:C ring) /\ ring_homomorphism((fraction_ring(
                      adic_completion_ring (ring_of_integers (l:B ring))
                      (W:B->bool))),c:C ring)
    (ph:((num->B->bool)#(num->B->bool)->bool)->C)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
          RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier
          (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_GALOIS_GROUP o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module integer_ring (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (unit_group (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n)
    (\f x. (f:C->C) x) /\ discrete_group_module integer_ring (galois_group(
                (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                      ring)) (ph o (adic_completion_field_hom (
                            ring_of_integers (k:A ring),ring_of_integers
                            (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (krull_topology((fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                 ring)) (ph o (adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))))
    (unit_group (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n)
    (\f x. (f:C->C) x) /\ profinite_group (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))))
    (krull_topology((fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))),(c:C
                 ring)) (ph o (adic_completion_field_hom
                 (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                 (h:A->B) (P:A->bool) (W:B->bool))))` STRIP_ASSUME_TAC
    THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP;
          DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    MP_TAC(ASSUME `galois_extension((fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool)))
                   ,c:C ring) (
                 (ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                 (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
                  (P:A->bool) (W:B->bool)))`) THEN
      SIMP_TAC[galois_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module integer_ring
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (unit_group
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) (W:B->bool))),\n x.
          group_zpow (unit_group (fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)))) x
          n) (\f y. adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
          (W:B->bool) (W:B->bool) y) /\ discrete_group_module integer_ring
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (
            discrete_topology(group_carrier
                (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))))
    (unit_group (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) (W:B->bool))),\n x.
     group_zpow (unit_group (fraction_ring(adic_completion_ring
                       (ring_of_integers (l:B ring)) (W:B->bool)))) x n)
    (\f y. adic_completion_field_hom
     (ring_of_integers (l:B ring),ring_of_integers (l:B ring)) f
     (W:B->bool) (W:B->bool) y) /\ profinite_group
    (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool)) (
            discrete_topology(group_carrier
                (decomposition_group(k,(l:B ring)) (h:A->B) (W:B->bool))))
    /\ module_homomorphism integer_ring ((unit_group (fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool))),\n
                x. group_zpow (unit_group (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool)))) x n),(unit_group
                (c:C ring),\n x. group_zpow (unit_group (c:C ring)) x n))
    (ph:((num->B->bool)#(num->B->bool)->bool)->C)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
          DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[discrete_group_module] THEN DISCH_TAC
      THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GROUP_FINITE_DISCRETE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_UNIT_GROUP_MODULE THEN FIRST_ASSUM
        ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g x. g IN group_carrier (galois_group((fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool))),(
                      c:C ring)) (ph o (adic_completion_field_hom
                      (ring_of_integers (k:A ring),ring_of_integers
                       (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))) /\
    x IN group_carrier(unit_group (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool)))) ==>
    (ph:((num->B->bool)#(num->B->bool)->bool)->C) (
          adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
          ((rho:(C->C)->B->B) g) (W:B->bool) (W:B->bool) x) = (g:C->C)
    (ph x)` (LABEL_TAC "cmp3") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rho0" (MATCH_MP_TAC o CONJUNCT2 o C MP (ASSUME `(g:C->C) IN
                  group_carrier (galois_group((fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))),(c:C ring))
                        (ph o (adic_completion_field_hom (ring_of_integers
                                     (k:A ring),ring_of_integers
                                     (l:B ring)) (h:A->B) (P:A->bool)
                               (W:B->bool))))`) o SPEC `g:C->C`) THEN
    UNDISCH_TAC `(x:(num->B->bool)#(num->B->bool)->bool) IN group_carrier(
            unit_group (fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool))))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f y. f IN group_carrier
    (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)) /\ y IN
    ring_carrier (fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring)) (W:B->bool)))
                ==> adic_completion_field_hom
                  (ring_of_integers (l:B ring),ring_of_integers l) f
                  (W:B->bool) W y IN ring_carrier (fraction_ring(
                              adic_completion_ring
                              (ring_of_integers (l:B ring)) (W:B->bool)))`
                  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`;
                 `ring_of_integers(l:B ring)`; `f:B->B`; `W:B->bool`;
                 `W:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
              ring_automorphism];
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
              CONJUNCT1) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  USE_THEN "rho1" (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM] o
    C MP (ASSUME `(g:C->C) IN group_carrier (galois_group((fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool))),(c:C ring)) (
                      (ph:((num->B->bool)#(num->B->bool)->bool)->C) o
                      (adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l:B ring))
                       (h:A->B) (P:A->bool) (W:B->bool))))`) o SPEC
      `g:C->C`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In the p-adic setting a Frobenius lift gives a coset of the unramified    *)
(* level of degree N that acts on the roots of unity of order q^N - 1 as the *)
(* Frobenius and whose carry classes with the fixed elements are classes of  *)
(* the level.                                                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_UNRAMIFIED_CARRY_CLASS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) M N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        maximal_ideal (subring_generated k {x | integral_element
                      (padic_integer_ring q,k)
                      (h o padic_integer_inclusion q) x}) M /\ 0 < N
        ==> ?s. s IN group_carrier (quotient_group (galois_group(k,c) j)
                (group_carrier(galois_group((subfield_generated c
                                   (IMAGE j (ring_carrier k) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I)))
          /\
                (!g y. g IN s /\ y IN ring_carrier c /\ ring_pow c y
                 (q EXP N - 1) = ring_1 c
                       ==> g y = ring_pow c y (CARD(ring_carrier(
                                          quotient_ring (subring_generated
                                          k {x | integral_element
                                          (padic_integer_ring q,k)
                                          (h o padic_integer_inclusion q)
                                          x}) (M:B->bool))))) /\
                (!m. m IN group_invariants (galois_group(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)
                     ==> (right_coset (subgroup_generated (FST(
                                          group_cochains (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) 2))
                                (group_cocycles (quotient_group
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                       subgroup_generated (unit_group c)
                                       (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                         , \n x. group_zpow (unit_group c)
                                       x n)
                                 (group_quotient_action (\f x. f x)) 2))
                          (group_coboundaries (quotient_group
                                 (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                 subgroup_generated (unit_group c)
                                 (group_invariants (subgroup_generated
                                        (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        c,\n x. group_zpow (unit_group c)
                                        x n) (\f x. f x)), \n x.
                                 group_zpow (unit_group c) x n)
                           (group_quotient_action (\f x. f x)) 2)
                          (group_carry_cocycle (quotient_group
                                 (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                 subgroup_generated (unit_group c)
                                 (group_invariants (subgroup_generated
                                        (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        c,\n x. group_zpow (unit_group c)
                                        x n) (\f x. f x)), \n x.
                                 group_zpow (unit_group c) x n)
                           (s:(C->C)->bool) (m:C))) IN (group_carrier(
                                   FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n)
                                       (group_quotient_action (\f x. f x))
                                       2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
               `M:B->bool`] PADIC_GALOIS_FROBENIUS_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `z:C->C`
                (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zf")))] THEN
  SUBGOAL_THEN `~((q:num) divides q EXP N - 1) /\
    ~((q:num) EXP N - 1 = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `1 < (q:num) EXP N` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `(q:num) EXP 0 < q EXP N ==> 1 < q EXP N`) THEN
      ASM_SIMP_TAC[LT_EXP] THEN
      ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= q ==> 1 < q`];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC; UNDISCH_TAC `1 < (q:num) EXP N` THEN ARITH_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) divides q EXP N` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) divides q EXP N - (q EXP N - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) EXP N - (q EXP N - 1) = 1` SUBST1_TAC THENL
     [UNDISCH_TAC `1 < (q:num) EXP N` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[DIVIDES_ONE; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier c /\ ring_pow c y (q EXP N - 1) =
    ring_1 c ==> (z:C->C) y = ring_pow c y (CARD(ring_carrier(
                      quotient_ring (subring_generated (k:B ring)
                            {x | integral_element (padic_integer_ring q,k)
                             ((h:((num->int->bool)#(num->int->bool)->bool)
                                 ->B) o padic_integer_inclusion q) x})
                      (M:B->bool))))` (LABEL_TAC "zN") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "zf" MATCH_MP_TAC THEN EXISTS_TAC `q
    EXP N - 1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
               `N:num`; `z:C->C`; `(CARD(ring_carrier(quotient_ring
                                 (subring_generated (k:B ring) {x |
                                        integral_element
                                        (padic_integer_ring q,k)
                                        ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                         padic_integer_inclusion q) x})
                                 (M:B->bool))))`]
         PADIC_ROOTS_OF_UNITY_LEVEL_FROBENIUS_COSET) THEN
  ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN USE_THEN "zN" ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`;
               `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
               `M:B->bool`; `a:num`; `z:C->C`; `N:num`]
         PADIC_ROOTS_OF_UNITY_LEVEL_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check
          (fun th -> aconv (concl th) `(CARD(ring_carrier(quotient_ring
                             (subring_generated (k:B ring) {x |
                                    integral_element
                                    (padic_integer_ring q,k) ((
                                          h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                          padic_integer_inclusion q) x})
                             (M:B->bool)))) = q EXP a`)) THEN
    USE_THEN "zN" ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> aconv (concl th) `(
                      CARD(ring_carrier(quotient_ring (subring_generated
                                       (k:B ring) {x | integral_element
                                          (padic_integer_ring q,k)
                                          ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                          padic_integer_inclusion q) x})
                                 (M:B->bool)))) = q EXP a`)) THEN
  EXISTS_TAC `(right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group((subfield_generated c (IMAGE
                                   (j:B->C) (ring_carrier (k:B ring))
                                   UNION {x | x IN ring_carrier c /\
                                         ring_pow c x (q EXP N - 1) =
                                         ring_1 c})),c) I)) (z:C->C))`
    THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
               `q EXP N - 1`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier
               (subfield_generated c (IMAGE (j:B->C)
                      (ring_carrier (k:B ring)) UNION {x | x IN
                            ring_carrier c /\ ring_pow c x (q EXP N - 1) =
                            ring_1 c}))`]
         GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_module integer_ring
    (galois_group(k:B ring,c:C ring) (j:B->C))
    (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
    (\f x. (f:C->C) x) /\ profinite_group
    (galois_group(k:B ring,c:C ring) (j:B->C))
    (krull_topology(k:B ring,c:C ring) (j:B->C))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    MP_TAC(ASSUME `galois_extension(k:B ring,c:C ring) j`) THEN
      SIMP_TAC[galois_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(galois_group(k:B ring,c:C ring) (j:B->C))`; `(unit_group
                     (c:C ring),\n x. group_zpow (unit_group c) x n)`; `\f
               x. (f:C->C) x`; `(group_carrier(galois_group((
                                       subfield_generated c (IMAGE
                                          (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))`]
         GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE (j:B->C)
                                         (ring_carrier (k:B ring)) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
               `(subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated c
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)`;
               `(group_quotient_action (\f x. (f:C->C) x))`; `2:num`]
         CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `group_carry_cocycle (quotient_group
          (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                      galois_group((subfield_generated c (IMAGE (j:B->C)
                                        (ring_carrier (k:B ring)) UNION
                                        {x | x IN ring_carrier c /\
                                         ring_pow c x (q EXP N - 1) =
                                         ring_1 c})),c) I))) (
          subgroup_generated (unit_group c) (group_invariants (
                      subgroup_generated
                      (galois_group(k:B ring,c:C ring) (j:B->C))
                      (group_carrier(galois_group((subfield_generated c
                                         (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                      (c:C ring),\n x. group_zpow (unit_group c) x n)
                (\f x. (f:C->C) x)), \n x. group_zpow (unit_group c) x n)
    (right_coset (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                 galois_group((subfield_generated c (IMAGE (j:B->C)
                                   (ring_carrier (k:B ring)) UNION
                                   {x | x IN ring_carrier c /\ ring_pow c
                                    x (q EXP N - 1) = ring_1 c})),c) I))
     (z:C->C)) (m:C)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE (j:B->C)
                                         (ring_carrier (k:B ring)) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
               `(subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated c
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)`;
               `(group_quotient_action (\f x. (f:C->C) x))`; `(right_coset
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE (j:B->C)
                                         (ring_carrier (k:B ring)) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (z:C->C))`;
               `m:C`] GROUP_CARRY_COCYCLE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN EXISTS_TAC
    `(krull_topology(k:B ring,c:C ring) (j:B->C))` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`integer_ring`;
                 `(galois_group(k:B ring,c:C ring) (j:B->C))`; `(
                       unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n)`; `\f x. (f:C->C) x`;
                 `(group_carrier(galois_group((subfield_generated c
                                     (IMAGE (j:B->C)
                                      (ring_carrier (k:B ring)) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))`] GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS)
      THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM
      ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a finite Galois level with a cyclic quotient of order n > 1 generated *)
(* by s, the inflation of the carry coset of (s,0) is no class of the Brauer *)
(* group: its cochain vanishes at a lift of the pair (s,s^(n-1)), while the  *)
(* members of a class have values in the units.                              *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_LEVEL_CARRY_ZERO_NOT_CLASS = prove
 (`!(j:A->B) k c e s.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s IN group_carrier (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) /\
          subgroup_generated (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) {s} = (
                quotient_group (galois_group(k:A ring,c:B ring) (j:A->B))
                (group_carrier(galois_group(subfield_generated (c:B ring)
                             (e:B->bool),c) I))) /\
        ~(CARD(group_carrier (quotient_group
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))) = 1)
        ==> ~((group_continuous_inflation
               (galois_group(k:A ring,c:B ring) (j:A->B))
               (krull_topology(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                           galois_group(subfield_generated (c:B ring)
                                 (e:B->bool),c) I))
               (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
               (\f x. (f:B->B) x) 2) (right_coset (subgroup_generated
                          (FST(group_cochains (quotient_group (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (subgroup_generated (unit_group (c:B ring))
                                (group_invariants (subgroup_generated
                                       (galois_group(k:A ring,c:B ring)
                                        (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (unit_group (c:B ring),\n x. group_zpow
                                  (unit_group c) x n) (\f x. (f:B->B) x)),
                                \n x. group_zpow (unit_group c) x n) 2))
                          (group_cocycles (quotient_group (
                                       galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                           (subgroup_generated (unit_group (c:B ring))
                            (group_invariants (subgroup_generated
                                   (galois_group(k:A ring,c:B ring)
                                    (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                   (c:B ring),\n x. group_zpow
                                   (unit_group c) x n) (\f x. (f:B->B) x))
                              , \n x. group_zpow (unit_group c) x n)
                           (group_quotient_action (\f x. (f:B->B) x)) 2))
                    (group_coboundaries (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n)
                     (group_quotient_action (\f x. (f:B->B) x)) 2)
                    (group_carry_cocycle (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n) (s:(B->B)->bool) (ring_0 c))) IN
              (group_carrier(FST(group_continuous_cohomology
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (krull_topology(k:A ring,c:B ring) (j:A->B))
                           (unit_group (c:B ring),\n x. group_zpow
                            (unit_group c) x n) (\f x. (f:B->B) x) 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
         GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (c:B ring) /\ profinite_group
    (galois_group(k:A ring,c:B ring) (j:A->B))
    (krull_topology(k:A ring,c:B ring) (j:A->B)) /\ discrete_group_module
    integer_ring (galois_group(k:A ring,c:B ring) (j:A->B))
    (krull_topology(k:A ring,c:B ring) (j:A->B))
    (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
    (\f x. (f:B->B) x) /\ group_module integer_ring
    (galois_group(k:A ring,c:B ring) (j:A->B))
    (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
    (\f x. (f:B->B) x)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP;
          DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
      MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      MP_TAC(ASSUME `galois_extension(k:A ring,c:B ring) j`) THEN
        SIMP_TAC[galois_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(galois_group(k:A ring,c:B ring) (j:A->B))`; `(unit_group
                     (c:B ring),\n x. group_zpow (unit_group c) x n)`; `\f
               x. (f:B->B) x`; `(group_carrier(galois_group(
                                 subfield_generated (c:B ring)
                                 (e:B->bool),c) I))`]
         GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))))` ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN EXISTS_TAC
    `(krull_topology(k:A ring,c:B ring) (j:A->B))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < CARD(group_carrier (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `s:(B->B)->bool` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(quotient_group
                   (galois_group(k:A ring,c:B ring) (j:A->B)) (
                         group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))`;
               `s:(B->B)->bool`] GROUP_CYCLIC_INDEX) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `CARD(group_carrier (
                        quotient_group
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))) - 1`
            th)) THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `1 < n ==> n - 1 < n`] THEN DISCH_TAC
    THEN DISCH_TAC THEN
  SUBGOAL_THEN `!t. t IN group_tuples (quotient_group
          (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                      galois_group(subfield_generated (c:B ring)
                            (e:B->bool),c) I))) 2 ==> (@ccy. ccy IN
          (right_coset (subgroup_generated (FST(group_cochains (
                                   quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n) 2))
                 (group_cocycles (quotient_group
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))
                  (subgroup_generated (unit_group (c:B ring)) (
                         group_invariants (subgroup_generated
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                               (c:B ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:B->B) x)), \n x. group_zpow
                   (unit_group c) x n)
                  (group_quotient_action (\f x. (f:B->B) x)) 2))
           (group_coboundaries (quotient_group
                  (galois_group(k:A ring,c:B ring) (j:A->B)) (
                          group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I)))
            (subgroup_generated (unit_group (c:B ring)) (group_invariants
                   (subgroup_generated
                    (galois_group(k:A ring,c:B ring) (j:A->B)) (
                          group_carrier(galois_group(subfield_generated
                                      (c:B ring) (e:B->bool),c) I)))
                   (unit_group (c:B ring),\n x. group_zpow (unit_group c)
                    x n) (\f x. (f:B->B) x)), \n x. group_zpow
             (unit_group c) x n)
            (group_quotient_action (\f x. (f:B->B) x)) 2) (
                 group_carry_cocycle (quotient_group
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I)))
                 (subgroup_generated (unit_group (c:B ring)) (
                        group_invariants (subgroup_generated
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                              (c:B ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:B->B) x)), \n x. group_zpow
                  (unit_group c) x n) (s:(B->B)->bool) (ring_0 c)))) t IN
    ring_carrier (c:B ring) /\ (t = (\i. if i = 0 then group_pow
                (quotient_group (galois_group(k:A ring,c:B ring) (j:A->B))
                 (group_carrier(galois_group(subfield_generated (c:B ring)
                              (e:B->bool),c) I))) (s:(B->B)->bool) 1 else
                group_pow (quotient_group
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (group_carrier(galois_group(subfield_generated
                                   (c:B ring) (e:B->bool),c) I))) s
                (CARD(group_carrier (quotient_group
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))) -
                 1)) ==> (@ccy. ccy IN (right_coset (subgroup_generated
                            (FST(group_cochains (quotient_group
                                       (galois_group(k:A ring,c:B ring)
                                        (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (subgroup_generated
                                  (unit_group (c:B ring)) (
                                        group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                        (unit_group (c:B ring),\n x.
                                         group_zpow (unit_group c) x n)
                                        (\f x. (f:B->B) x)), \n x.
                                  group_zpow (unit_group c) x n) 2))
                            (group_cocycles (quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. (f:B->B) x)) 2))
                      (group_coboundaries (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2)
                      (group_carry_cocycle (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (s:(B->B)->bool) (ring_0 c)))) t = ring_0 c)`
    (LABEL_TAC "rep") THENL
   [ABBREV_TAC `rp = (@ccy. ccy IN (right_coset (subgroup_generated
                      (FST(group_cochains (quotient_group (
                                       galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                           (subgroup_generated (unit_group (c:B ring))
                            (group_invariants (subgroup_generated
                                   (galois_group(k:A ring,c:B ring)
                                    (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                   (c:B ring),\n x. group_zpow
                                   (unit_group c) x n) (\f x. (f:B->B) x))
                              , \n x. group_zpow (unit_group c) x n) 2))
                      (group_cocycles (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2))
                (group_coboundaries (quotient_group
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I)))
                 (subgroup_generated (unit_group (c:B ring)) (
                        group_invariants (subgroup_generated
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                              (c:B ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:B->B) x)), \n x. group_zpow
                  (unit_group c) x n)
                 (group_quotient_action (\f x. (f:B->B) x)) 2) (
                      group_carry_cocycle (quotient_group
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))
                      (subgroup_generated (unit_group (c:B ring))
                       (group_invariants (subgroup_generated
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                              (c:B ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:B->B) x)), \n x. group_zpow
                       (unit_group c) x n) (s:(B->B)->bool) (ring_0 c))))`
    THEN
    SUBGOAL_THEN `(rp:(num->(B->B)->bool)->B) IN (right_coset (
                  subgroup_generated (FST(group_cochains (quotient_group
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                                    subgroup_generated
                                    (unit_group (c:B ring)) (
                                          group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                          (unit_group (c:B ring),\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. (f:B->B) x)), \n x.
                                    group_zpow (unit_group c) x n) 2))
                  (group_cocycles (quotient_group
                         (galois_group(k:A ring,c:B ring) (j:A->B))
                         (group_carrier(galois_group(subfield_generated
                                      (c:B ring) (e:B->bool),c) I)))
                   (subgroup_generated (unit_group (c:B ring)) (
                          group_invariants (subgroup_generated
                                (galois_group(k:A ring,c:B ring) (j:A->B))
                                (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                (c:B ring),\n x. group_zpow (unit_group c)
                                x n) (\f x. (f:B->B) x)), \n x. group_zpow
                    (unit_group c) x n)
                   (group_quotient_action (\f x. (f:B->B) x)) 2))
            (group_coboundaries (quotient_group
                   (galois_group(k:A ring,c:B ring) (j:A->B)) (
                         group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))
             (subgroup_generated (unit_group (c:B ring)) (group_invariants
                    (subgroup_generated
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))
                    (unit_group (c:B ring),\n x. group_zpow (unit_group c)
                     x n) (\f x. (f:B->B) x)), \n x. group_zpow
              (unit_group c) x n)
             (group_quotient_action (\f x. (f:B->B) x)) 2) (
                  group_carry_cocycle (quotient_group
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))
                  (subgroup_generated (unit_group (c:B ring)) (
                         group_invariants (subgroup_generated
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                               (c:B ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:B->B) x)), \n x. group_zpow
                   (unit_group c) x n) (s:(B->B)->bool) (ring_0 c)))`
      MP_TAC THENL
     [EXPAND_TAC "rp" THEN CONV_TAC SELECT_CONV THEN
      REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`group_mul (subgroup_generated (FST(
                                group_cochains (quotient_group (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                (subgroup_generated
                                 (unit_group (c:B ring)) (group_invariants
                                       (subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                       (unit_group (c:B ring),\n x.
                                        group_zpow (unit_group c) x n)
                                       (\f x. (f:B->B) x)), \n x.
                                 group_zpow (unit_group c) x n) 2))
                    (group_cocycles (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n)
                     (group_quotient_action (\f x. (f:B->B) x)) 2))
              (group_id (subgroup_generated (FST(group_cochains
                                 (quotient_group (
                                        galois_group(k:A ring,c:B ring)
                                        (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (subgroup_generated
                                  (unit_group (c:B ring)) (
                                        group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                        (unit_group (c:B ring),\n x.
                                         group_zpow (unit_group c) x n)
                                        (\f x. (f:B->B) x)), \n x.
                                  group_zpow (unit_group c) x n) 2))
                     (group_cocycles (quotient_group
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))
                      (subgroup_generated (unit_group (c:B ring))
                       (group_invariants (subgroup_generated
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                              (c:B ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:B->B) x)), \n x. group_zpow
                       (unit_group c) x n)
                      (group_quotient_action (\f x. (f:B->B) x)) 2)))
              (group_carry_cocycle (quotient_group
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))
               (subgroup_generated (unit_group (c:B ring)) (
                      group_invariants (subgroup_generated
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:B->B) x)), \n x.
                group_zpow (unit_group c) x n) (s:(B->B)->bool) (ring_0 c))
                `; `group_id (subgroup_generated (FST(group_cochains
                                (quotient_group (
                                       galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                (subgroup_generated
                                 (unit_group (c:B ring)) (group_invariants
                                       (subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                       (unit_group (c:B ring),\n x.
                                        group_zpow (unit_group c) x n)
                                       (\f x. (f:B->B) x)), \n x.
                                 group_zpow (unit_group c) x n) 2))
                    (group_cocycles (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n)
                     (group_quotient_action (\f x. (f:B->B) x)) 2))`;
              `(group_carry_cocycle (quotient_group
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (group_carrier(galois_group(subfield_generated
                                   (c:B ring) (e:B->bool),c) I)))
                (subgroup_generated (unit_group (c:B ring)) (
                       group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                 (unit_group c) x n) (s:(B->B)->bool) (ring_0 c))`] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`integer_ring`; `FST(group_cochains (quotient_group
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                               subgroup_generated (unit_group (c:B ring))
                               (group_invariants (subgroup_generated
                                      (galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                (unit_group (c:B ring),\n x. group_zpow
                                 (unit_group c) x n) (\f x. (f:B->B) x)),
                               \n x. group_zpow (unit_group c) x n) 2)`;
                   `SND(group_cochains (quotient_group
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                              subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n) 2)`;
                   `(group_coboundaries (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n)
                     (group_quotient_action (\f x. (f:B->B) x)) 2)`]
             SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [MATCH_MP_TAC SUBMODULE_GROUP_COBOUNDARIES THEN FIRST_ASSUM
        ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
        REWRITE_TAC[SUBGROUP_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(num->(B->B)->bool)->B`
            (X_CHOOSE_THEN `ccy:(num->(B->B)->bool)->B` STRIP_ASSUME_TAC))
      THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I)))`;
                 `(subgroup_generated (unit_group (c:B ring)) (
                         group_invariants (subgroup_generated
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                               (c:B ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:B->B) x)), \n x. group_zpow
                   (unit_group c) x n)`; `2:num`] GROUP_COCHAINS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
            check (fun th -> concl th = `group_module integer_ring
                  (quotient_group
                   (galois_group(k:A ring,c:B ring) (j:A->B)) (
                         group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))
                  (subgroup_generated (unit_group (c:B ring)) (
                         group_invariants (subgroup_generated
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                               (c:B ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:B->B) x)), \n x. group_zpow
                   (unit_group c) x n)
                  (group_quotient_action (\f x. (f:B->B) x))`));
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED; FST] THEN
    SUBGOAL_THEN `(b:(num->(B->B)->bool)->B) IN group_carrier(FST(
                  group_cochains (quotient_group
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I)))
                  (subgroup_generated (unit_group (c:B ring)) (
                         group_invariants (subgroup_generated
                               (galois_group(k:A ring,c:B ring) (j:A->B))
                               (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                               (c:B ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:B->B) x)), \n x. group_zpow
                   (unit_group c) x n) 2))` MP_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `FST(group_cochains (quotient_group
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                              subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n) 2)`;
                  `SND(group_cochains (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n) 2)`;
                  `(group_coboundaries (quotient_group
                          (galois_group(k:A ring,c:B ring) (j:A->B))
                          (group_carrier(galois_group(subfield_generated
                                       (c:B ring) (e:B->bool),c) I)))
                    (subgroup_generated (unit_group (c:B ring))
                     (group_invariants (subgroup_generated
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:B->B) x)), \n x.
                     group_zpow (unit_group c) x n)
                    (group_quotient_action (\f x. (f:B->B) x)) 2)`]
            SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [MATCH_MP_TAC SUBMODULE_GROUP_COBOUNDARIES THEN FIRST_ASSUM
        ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(LABEL_TAC "bval" o CONJUNCT1 o CONJUNCT2) THEN
    X_GEN_TAC `t:num->(B->B)->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; group_carry_cocycle; SUBGROUP_GENERATED;
            UNIT_GROUP] THEN
    SUBGOAL_THEN `(b:(num->(B->B)->bool)->B) t IN ring_carrier c`
      ASSUME_TAC THENL
     [USE_THEN "bval" (MP_TAC o C MP (ASSUME `(t:num->(B->B)->bool) IN
                  group_tuples (quotient_group
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (group_carrier(galois_group(subfield_generated
                                     (c:B ring) (e:B->bool),c) I))) 2`) o
            SPEC `t:num->(B->B)->bool`) THEN
      MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> (x:B) IN s ==> x IN
              t`) THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
        `group_carrier(unit_group (c:B ring))` THEN CONJ_TAC THENL
       [REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
        REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0; RING_1];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      SUBGOAL_THEN `CARD(group_carrier (quotient_group
                    (galois_group(k:A ring,c:B ring) (j:A->B)) (
                          group_carrier(galois_group(subfield_generated
                                      (c:B ring) (e:B->bool),c) I)))) <= 1
        + (CARD(group_carrier (quotient_group
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (group_carrier(galois_group(subfield_generated
                                   (c:B ring) (e:B->bool),c) I)))) - 1)`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z1 z2:B->B. z1 IN group_carrier
    (galois_group(k:A ring,c:B ring) (j:A->B)) /\ z2 IN group_carrier
    (galois_group(k:A ring,c:B ring) (j:A->B)) /\ right_coset
    (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                galois_group(subfield_generated (c:B ring) (e:B->bool),c)
                I)) z1 = group_pow (quotient_group
          (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                      galois_group(subfield_generated (c:B ring)
                            (e:B->bool),c) I))) s 1 /\ right_coset
    (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                galois_group(subfield_generated (c:B ring) (e:B->bool),c)
                I)) z2 = group_pow (quotient_group
          (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                      galois_group(subfield_generated (c:B ring)
                            (e:B->bool),c) I))) s (CARD(group_carrier
                (quotient_group (galois_group(k:A ring,c:B ring) (j:A->B))
                 (group_carrier(galois_group(subfield_generated (c:B ring)
                              (e:B->bool),c) I)))) - 1)` STRIP_ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`(quotient_group
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))`;
                `s:(B->B)->bool`] GROUP_POW) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `CARD(
                        group_carrier (quotient_group
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I)))) - 1` th))
      THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\i. if i = 0 then (z1:B->B) else z2) IN group_tuples
    (galois_group(k:A ring,c:B ring) (j:A->B)) 2 /\ right_coset
    (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                galois_group(subfield_generated (c:B ring) (e:B->bool),c)
                I)) o (\i. if i = 0 then (z1:B->B) else z2) = (\i. if i =
          0 then group_pow (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) (s:(B->B)->bool) 1
          else group_pow (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) s (CARD(
                      group_carrier (quotient_group
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))) -
                1)) /\ (\i. if i = 0 then group_pow (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) (s:(B->B)->bool) 1
          else group_pow (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) s (CARD(
                      group_carrier (quotient_group
                            (galois_group(k:A ring,c:B ring) (j:A->B))
                            (group_carrier(galois_group(subfield_generated
                                         (c:B ring) (e:B->bool),c) I)))) -
                1)) IN group_tuples (quotient_group
          (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                      galois_group(subfield_generated (c:B ring)
                            (e:B->bool),c) I))) 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_TUPLES; FUN_EQ_THM; o_THM] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[group_continuous_inflation;
          group_continuous_compatible_cohomology_map;
          group_compatible_cochain_map] THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(galois_group(k:A ring,c:B ring) (j:A->B))`;
               `(krull_topology(k:A ring,c:B ring) (j:A->B))`; `(
                     unit_group (c:B ring),\n x. group_zpow (unit_group c)
                     x n)`; `\f x. (f:B->B) x`; `2:num`]
         CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `ccy:(num->B->B)->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
               `(galois_group(k:A ring,c:B ring) (j:A->B))`; `(unit_group
                     (c:B ring),\n x. group_zpow (unit_group c) x n)`;
               `2:num`] GROUP_COCHAINS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
          check (fun th -> concl th = `group_module integer_ring
                (galois_group(k:A ring,c:B ring) (j:A->B)) (unit_group
                      (c:B ring),\n x. group_zpow (unit_group c) x n)
                (\f x. (f:B->B) x)`));
    STRIP_TAC] THEN
  SUBGOAL_THEN `(group_continuous_coboundaries
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (krull_topology(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:B->B) x) 2) subgroup_of FST(group_cochains
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n) 2)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `FST(group_cochains
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) 2)`; `SND(group_cochains
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) 2)`; `(
                      group_continuous_coboundaries
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (krull_topology(k:A ring,c:B ring) (j:A->B))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:B->B) x) 2)`]
          SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:(num->B->B)->B. f IN EXTENSIONAL
    (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2) /\
    (!t. t IN group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2
     ==> f t IN ring_carrier (c:B ring)) ==> group_mul (subgroup_generated
          (FST(group_cochains (galois_group(k:A ring,c:B ring) (j:A->B))
               (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
               2)) (group_continuous_cocycles
                (galois_group(k:A ring,c:B ring) (j:A->B))
                (krull_topology(k:A ring,c:B ring) (j:A->B)) (unit_group
                      (c:B ring),\n x. group_zpow (unit_group c) x n)
                (\f x. (f:B->B) x) 2)) (group_id (subgroup_generated
                (FST(group_cochains
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (unit_group (c:B ring),\n x. group_zpow
                      (unit_group c) x n) 2)) (group_continuous_cocycles
                      (galois_group(k:A ring,c:B ring) (j:A->B))
                      (krull_topology(k:A ring,c:B ring) (j:A->B))
                      (unit_group (c:B ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:B->B) x) 2))) f = f`
    (LABEL_TAC "lid") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:num->B->B` THEN
      COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN
    UNDISCH_TAC `(f:(num->B->B)->B) IN EXTENSIONAL
      (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2)` THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `t:num->B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(RESTRICTION
          (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2)
          (\t. (@ccy. ccy IN (right_coset (subgroup_generated (
                                  FST(group_cochains (quotient_group
                                          (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                      (subgroup_generated
                                       (unit_group (c:B ring)) (
                                          group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                          (unit_group (c:B ring),\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. (f:B->B) x)), \n x.
                                       group_zpow (unit_group c) x n) 2))
                            (group_cocycles (quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. (f:B->B) x)) 2))
                      (group_coboundaries (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2)
                      (group_carry_cocycle (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (s:(B->B)->bool) (ring_0 c)))) (right_coset
                 (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                             galois_group(subfield_generated (c:B ring)
                                   (e:B->bool),c) I)) o t))) IN
    EXTENSIONAL
    (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2) /\
    (!t. t IN group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2
     ==> (RESTRICTION
          (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2)
          (\t. (@ccy. ccy IN (right_coset (subgroup_generated (
                                  FST(group_cochains (quotient_group
                                          (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                      (subgroup_generated
                                       (unit_group (c:B ring)) (
                                          group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                          (unit_group (c:B ring),\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. (f:B->B) x)), \n x.
                                       group_zpow (unit_group c) x n) 2))
                            (group_cocycles (quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. (f:B->B) x)) 2))
                      (group_coboundaries (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2)
                      (group_carry_cocycle (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (s:(B->B)->bool) (ring_0 c)))) (right_coset
                 (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                             galois_group(subfield_generated (c:B ring)
                                   (e:B->bool),c) I)) o t))) t IN
     ring_carrier (c:B ring)) /\ (RESTRICTION
          (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2)
          (\t. (@ccy. ccy IN (right_coset (subgroup_generated (
                                  FST(group_cochains (quotient_group
                                          (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                      (subgroup_generated
                                       (unit_group (c:B ring)) (
                                          group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                          (unit_group (c:B ring),\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. (f:B->B) x)), \n x.
                                       group_zpow (unit_group c) x n) 2))
                            (group_cocycles (quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. (f:B->B) x)) 2))
                      (group_coboundaries (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2)
                      (group_carry_cocycle (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (s:(B->B)->bool) (ring_0 c)))) (right_coset
                 (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                             galois_group(subfield_generated (c:B ring)
                                   (e:B->bool),c) I)) o t)))
    (\i. if i = 0 then (z1:B->B) else z2) = ring_0 c` STRIP_ASSUME_TAC
    THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:num->B->B` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "rep" (MP_TAC o SPEC `right_coset
              (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                          galois_group(subfield_generated (c:B ring)
                                (e:B->bool),c) I)) o (t:num->B->B)`) THEN
        ANTS_TAC THENL
       [UNDISCH_TAC `(t:num->B->B) IN group_tuples
        (galois_group(k:A ring,c:B ring) (j:A->B)) 2` THEN
        REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN
          ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
        SIMP_TAC[]];
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "rep" (MP_TAC o SPEC `(\i. if i = 0 then group_pow
                    (quotient_group
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))
                    (s:(B->B)->bool) 1 else group_pow (quotient_group
                          (galois_group(k:A ring,c:B ring) (j:A->B))
                          (group_carrier(galois_group(subfield_generated
                                       (c:B ring) (e:B->bool),c) I))) s
                    (CARD(group_carrier (quotient_group
                                (galois_group(k:A ring,c:B ring) (j:A->B))
                                (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I)))) - 1))`)
        THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `dv = (RESTRICTION
          (group_tuples (galois_group(k:A ring,c:B ring) (j:A->B)) 2)
          (\t. (@ccy. ccy IN (right_coset (subgroup_generated (
                                  FST(group_cochains (quotient_group
                                          (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                      (subgroup_generated
                                       (unit_group (c:B ring)) (
                                          group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                          (unit_group (c:B ring),\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. (f:B->B) x)), \n x.
                                       group_zpow (unit_group c) x n) 2))
                            (group_cocycles (quotient_group (
                                         galois_group(k:A ring,c:B ring)
                                         (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                             (subgroup_generated (unit_group (c:B ring))
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (unit_group (c:B ring),\n x. group_zpow
                                (unit_group c) x n) (\f x. (f:B->B) x)),
                              \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. (f:B->B) x)) 2))
                      (group_coboundaries (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. (f:B->B) x)) 2)
                      (group_carry_cocycle (quotient_group
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (
                             subgroup_generated (unit_group (c:B ring))
                             (group_invariants (subgroup_generated
                                    (galois_group(k:A ring,c:B ring)
                                     (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                    (c:B ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:B->B) x))
                               , \n x. group_zpow (unit_group c) x n)
                       (s:(B->B)->bool) (ring_0 c)))) (right_coset
                 (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                             galois_group(subfield_generated (c:B ring)
                                   (e:B->bool),c) I)) o t)))` THEN
  SUBGOAL_THEN `(dv:(num->B->B)->B) IN right_coset (subgroup_generated
          (FST(group_cochains (galois_group(k:A ring,c:B ring) (j:A->B))
               (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
               2)) (group_continuous_cocycles
                (galois_group(k:A ring,c:B ring) (j:A->B))
                (krull_topology(k:A ring,c:B ring) (j:A->B)) (unit_group
                      (c:B ring),\n x. group_zpow (unit_group c) x n)
                (\f x. (f:B->B) x) 2)) (group_continuous_coboundaries
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (krull_topology(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:B->B) x) 2) ccy` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "right_coset"
       with Failure _ -> false))) THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MAP_EVERY EXISTS_TAC [`group_id (subgroup_generated (FST(
                              group_cochains
                              (galois_group(k:A ring,c:B ring) (j:A->B))
                              (unit_group (c:B ring),\n x. group_zpow
                               (unit_group c) x n) 2)) (
                        group_continuous_cocycles
                        (galois_group(k:A ring,c:B ring) (j:A->B))
                        (krull_topology(k:A ring,c:B ring) (j:A->B))
                        (unit_group (c:B ring),\n x. group_zpow
                         (unit_group c) x n) (\f x. (f:B->B) x) 2))`;
            `dv:(num->B->B)->B`] THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBGROUP_GENERATED] THEN MATCH_MP_TAC IN_SUBGROUP_ID
      THEN FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN USE_THEN "lid" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `hb:(num->B->B)->B`
          (X_CHOOSE_THEN `cy:(num->B->B)->B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
          (fun th -> concl th = `(cy:(num->B->B)->B) = ccy`)) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(\i. if i = 0 then (z1:B->B) else z2)`
          o check (fun th -> concl th = `(dv:(num->B->B)->B) = group_mul
                (subgroup_generated (FST(group_cochains
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (unit_group (c:B ring),\n x. group_zpow
                              (unit_group c) x n) 2)) (
                       group_continuous_cocycles
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (krull_topology(k:A ring,c:B ring) (j:A->B))
                       (unit_group (c:B ring),\n x. group_zpow
                        (unit_group c) x n) (\f x. (f:B->B) x) 2)) hb ccy`))
    THEN
  ASM_REWRITE_TAC[RESTRICTION; SUBGROUP_GENERATED; UNIT_GROUP] THEN
  SUBGOAL_THEN `(hb:(num->B->B)->B) (\i. if i = 0 then (z1:B->B) else z2)
    IN group_carrier(unit_group (c:B ring)) /\ (ccy:(num->B->B)->B)
    (\i. if i = 0 then (z1:B->B) else z2) IN group_carrier(unit_group c)`
    MP_TAC THENL
   [SUBGOAL_THEN `(hb:(num->B->B)->B) IN group_carrier(FST(group_cochains
                (galois_group(k:A ring,c:B ring) (j:A->B)) (unit_group
                      (c:B ring),\n x. group_zpow (unit_group c) x n) 2))
    /\ (ccy:(num->B->B)->B) IN group_carrier(FST(group_cochains
                (galois_group(k:A ring,c:B ring) (j:A->B)) (unit_group
                      (c:B ring),\n x. group_zpow (unit_group c) x n) 2))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o MATCH_MP
              SUBGROUP_OF_IMP_SUBSET o
          check (fun th -> aconv (concl th) `(
                       group_continuous_coboundaries
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (krull_topology(k:A ring,c:B ring) (j:A->B))
                       (unit_group (c:B ring),\n x. group_zpow
                        (unit_group c) x n) (\f x. (f:B->B) x) 2)
                 subgroup_of FST(group_cochains
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (unit_group (c:B ring),\n x. group_zpow
                        (unit_group c) x n) 2)`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `(ccy:(num->B->B)->B) IN group_continuous_cocycles
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (krull_topology(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:B->B) x) 2` THEN
        REWRITE_TAC[group_continuous_cocycles; group_continuous_cochains;
                IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC
                  `(\i. if i = 0 then (z1:B->B) else z2)` o CONJUNCT1 o
                  CONJUNCT2)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_MUL) THEN
  DISCH_THEN(fun th ->
          DISCH_THEN(fun eq -> MP_TAC(REWRITE_RULE[SYM eq] th))) THEN
  REWRITE_TAC[RING_UNIT_0] THEN MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING
    THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Completions in a tower. For number fields k -> l -> l' and primes P under *)
(* W under W', the prime W is nonzero and is the contraction of W', and the  *)
(* completion L_W -> L'_W' is a field monomorphism that carries the          *)
(* completion K_P -> L_W to the completion K_P -> L'_W'.                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TOWER_COMPLETION = prove
 (`!k:A ring l:B ring h P W (l':D ring) j W'.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        prime_ideal (ring_of_integers l') W' /\ IMAGE j W SUBSET W'
        ==> ~(W = {ring_0 l}) /\ ~(W' = {ring_0 l'}) /\
            {y | y IN ring_carrier(ring_of_integers l) /\ j y IN W'} = W /\
            IMAGE ((j:B->D) o h) P SUBSET W' /\
            ring_monomorphism((fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool)))
                      ,(fraction_ring(adic_completion_ring
                              (ring_of_integers (l':D ring)) (W':D->bool))))
              (adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
               (j:B->D) (W:B->bool) (W':D->bool)) /\
            (!x. x IN ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))) ==>
             (adic_completion_field_hom
              (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
              (j:B->D) (W:B->bool) (W':D->bool))((
                         adic_completion_field_hom (ring_of_integers
                               (k:A ring),ring_of_integers (l:B ring))
                         (h:A->B) (P:A->bool) (W:B->bool)) x) =
             (adic_completion_field_hom
              (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
              ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
         NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`l:B ring`; `l':D ring`; `j:B->D`; `W:B->bool`; `W':D->bool`]
         NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(
          (ring_of_integers (k:A ring)),(ring_of_integers (l:B ring)))
    (h:A->B) /\ ring_monomorphism(
          (ring_of_integers (l:B ring)),(ring_of_integers (l':D ring)))
    (j:B->D)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`;
               `(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`; `h:A->B`; `j:B->D`;
               `P:A->bool`; `W:B->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))
                          a})`; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    DISCH_THEN(MP_TAC o SPEC `x:(num->A->bool)#(num->A->bool)->bool`) THEN
      ASM_REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The texts from the local class field theory of ANT/. The block of a text  *)
(* that says: the image of u along the restriction map and ph is the         *)
(* inflated carry class of a Frobenius coset s at the unramified level of    *)
(* degree |D_W| and of a uniformizer t, is folded into locu_carry            *)
(* (locu_data for given s and t, locu_class_eq for its equation), the group  *)
(* H^2(D_W,L_W^x) into locu_h2 and the map along the restriction and ph      *)
(* into locu_map; every text is the unfolding of a theorem stated with       *)
(* them. locu_class is the class of H^2(D_W,L_W^x) that corresponds to the   *)
(* fundamental class of the extension L_W of K_P, and a class has the data   *)
(* of a text exactly if it is locu_class (LOCU_BRIDGE).                      *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("kpt",`:(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("lwt",`:(num->B->bool)#(num->B->bool)->bool`);;

let locu_class_eq = new_definition
 `locu_class_eq (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
             (c:C ring,ph:lwt->C)
             (u:((num->B->B)->lwt)->bool)
             (s:(C->C)->bool) (t:A) <=>
    group_continuous_compatible_cohomology_map (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (krull_topology((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W))) (unit_group c,\n x.
    group_zpow (unit_group c) x n) (\f x. f x) 2 (\g. @f. f IN group_carrier
    (decomposition_group(k,l) h W) /\ !y. y IN ring_carrier (fraction_ring(
    adic_completion_ring (ring_of_integers l) W)) ==>
    ph(adic_completion_field_hom (ring_of_integers l,ring_of_integers l) f W
    W y) = g(ph y)) ph u = group_continuous_inflation (galois_group(
    (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (krull_topology((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
    (right_coset (subgroup_generated (FST(group_cochains (quotient_group
    (galois_group( (fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W))) (group_carrier(galois_group(
    (subfield_generated c (IMAGE (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)) (ring_carrier
    (fraction_ring( adic_completion_ring (ring_of_integers k) P))) UNION {x |
    x IN ring_carrier c /\ ring_pow c x ((CARD(ring_carrier(quotient_ring
    (ring_of_integers k) P))) EXP CARD(group_carrier
    (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c) I)))
    (subgroup_generated (unit_group c) (group_invariants (subgroup_generated
    (galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) 2)) (group_cocycles (quotient_group (
    galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W))) (group_carrier(galois_group(
    (subfield_generated c (IMAGE (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)) (ring_carrier
    (fraction_ring( adic_completion_ring (ring_of_integers k) P))) UNION {x |
    x IN ring_carrier c /\ ring_pow c x ((CARD(ring_carrier(quotient_ring
    (ring_of_integers k) P))) EXP CARD(group_carrier
    (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c) I)))
    (subgroup_generated (unit_group c) (group_invariants (subgroup_generated
    (galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f x)) 2))
    (group_coboundaries (quotient_group (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group( (subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (subgroup_generated (unit_group c) (group_invariants
    (subgroup_generated (galois_group((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f x)) 2)
    (group_carry_cocycle (quotient_group (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group( (subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (subgroup_generated (unit_group c) (group_invariants
    (subgroup_generated (galois_group((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) s (ph(( adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W) (ring_fractionate (
    adic_completion_ring (ring_of_integers k) P) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) P) a}
    (adic_completion_ring_map (ring_of_integers k) P t))))))
`;;

let locu_data = new_definition
 `locu_data (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
            (c:C ring,ph:lwt->C) (u:((num->B->B)->lwt)->bool)
            (s:(C->C)->bool) (t:A) <=>
    s IN group_carrier (quotient_group (galois_group(
    (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) /\ (!g x. g IN s /\ x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier( quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c ==> g
    x = ring_pow c x (CARD(ring_carrier( quotient_ring (ring_of_integers k)
    P)))) /\ t IN P /\ ideal_valuation (ring_of_integers k) P
    (ideal_generated (ring_of_integers k) {t}) = 1 /\
    locu_class_eq (k,l) h P W (c,ph) u s t`;;

let locu_carry = new_definition
 `locu_carry (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
             (c:C ring,ph:lwt->C) (u:((num->B->B)->lwt)->bool) <=>
    ?s t. locu_data (k,l) h P W (c,ph) u s t`;;

let locu_h2 = new_definition
 `locu_h2 (k:A ring,l:B ring) (h:A->B) (W:B->bool) =
    FST(group_cohomology (decomposition_group(k,l) h W)
          (unit_group
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
           \n x. group_zpow
                  (unit_group
                    (fraction_ring(adic_completion_ring
                      (ring_of_integers l) W))) x n)
          (\f y. adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) 2)`;;

let locu_map = new_definition
 `locu_map (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
           (c:C ring,ph:lwt->C) =
    group_continuous_compatible_cohomology_map
      (galois_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
        (ph o adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))
      (krull_topology
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
        (ph o adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
      (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))
                   ==> ph(adic_completion_field_hom
                           (ring_of_integers l,ring_of_integers l)
                           f W W y) =
                       g(ph y))
      ph`;;

let locu_class = new_definition
 `locu_class (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool) =
    group_compatible_cohomology_map
      (decomposition_group(k,l) h W)
      (unit_group
        (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
       \n x. group_zpow
              (unit_group
                (fraction_ring(adic_completion_ring
                  (ring_of_integers l) W))) x n)
      (\f y. adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l) f W W y)
      2
      (\f x. if x IN ring_carrier
                      (fraction_ring(adic_completion_ring
                        (ring_of_integers l) W))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W x
             else x)
      (\x. x)
      (local_extension_fundamental_class
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),
         fraction_ring(adic_completion_ring (ring_of_integers l) W))
        (adic_completion_field_hom
          (ring_of_integers k,ring_of_integers l) h P W))`;;

let LOCU_SETUP = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
    algebraically_closed_field c /\
    ring_monomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
    algebraic_extension
     (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
     (ph o adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) h P W)
    ==> local_field
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ring_char
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) = 0 /\
        finite_extension
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        galois_extension
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        extension_degree
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) =
        CARD(group_carrier(decomposition_group(k,l) h W)) /\
        algebraic_closure
         (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
        group_isomorphism
         (decomposition_group(k,l) h W,
          galois_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P),
            fraction_ring(adic_completion_ring (ring_of_integers l) W))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
         (\f x. if x IN ring_carrier
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))
                then adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f W W x
                else x) /\
        group_module integer_ring (decomposition_group(k,l) h W)
         (unit_group
           (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
          \n x. group_zpow
                 (unit_group
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers l) W))) x n)
         (\f y. adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) f W W y) /\
        FINITE(group_carrier(decomposition_group(k,l) h W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`;
                `ph:lwt->C`]
    LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[algebraic_closure] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        (h:A->B) P W`;
      `ph:lwt->C`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
      `c:C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                  `W:B->bool`] NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP)
                    THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
      DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
    ASM_REWRITE_TAC[discrete_group_module] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] FINITE_GALOIS_GROUP) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      REWRITE_TAC[decomposition_group] THEN
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group acts on the units of L_W through its isomorphism  *)
(* with the Galois group of L_W over K_P, and the restriction map of the     *)
(* absolute Galois group of K_P induces the automorphisms on L_W: so the     *)
(* class formation of the local field and the embedding of H^2(D_W,L_W^x)    *)
(* into the Brauer group of K_P are those of the extension L_W of K_P.       *)
(* ------------------------------------------------------------------------- *)

let LOCU_MAIN = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph. number_field k /\ number_field l
   /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) ==> locu_class (k,l) h P W IN
   group_carrier(locu_h2 (k,l) h W) /\ group_carrier(locu_h2 (k,l) h W)
   HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h W)) /\
   subgroup_generated (locu_h2 (k,l) h W) {locu_class (k,l) h P W} = locu_h2
   (k,l) h W /\ (!S. S subgroup_of decomposition_group(k,l) h W ==>
   trivial_group(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 1)) /\
   group_carrier(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) HAS_SIZE CARD S /\
   subgroup_generated (FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2))
   {group_cohomology_restriction (decomposition_group(k,l) h W) S
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2 (locu_class (k,l) h P
   W)} = FST(group_cohomology (subgroup_generated (decomposition_group(k,l)
   h W) S) (unit_group(fraction_ring(adic_completion_ring (ring_of_integers
   l) W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) /\ (!u. u IN
   group_carrier(locu_h2 (k,l) h W) ==> (locu_map (k,l) h P W (c,ph) u =
   local_brauer_class (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) (CARD(group_carrier(decomposition_group(k,l)
   h W))) <=> u = locu_class (k,l) h P W)) /\ IMAGE (locu_map (k,l) h P W
   (c,ph)) (group_carrier(locu_h2 (k,l) h W)) = IMAGE
   (group_continuous_inflation
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (krull_topology(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x) 2) (group_carrier(FST(group_cohomology (quotient_group
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (subgroup_generated (unit_group c) (group_invariants
   (subgroup_generated (galois_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) P),c) (ph o adic_completion_field_hom
   (ring_of_integers k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x)),\n x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f
   x)) 2))) /\ (!u u'. u IN group_carrier(locu_h2 (k,l) h W) /\ u' IN
   group_carrier(locu_h2 (k,l) h W) /\ locu_map (k,l) h P W (c,ph) u =
   locu_map (k,l) h P W (c,ph) u' ==> u = u')`,
  REWRITE_TAC[locu_h2; locu_map] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`;
                `ph:lwt->C`]
    LOCU_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`;
                `ph:lwt->C`]
    LOCAL_GALOIS_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
     THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
     THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) P W` THEN
  ABBREV_TAC `D = decomposition_group(k:A ring,l:B ring) (h:A->B) W` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d_inv:(lwt->lwt)->B->B` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure]) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_homomorphism (L:lwt ring,c) (ph:lwt->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension (K:kpt ring,c:C ring) ((ph:lwt->C) o (i:kpt->lwt))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION THEN
    ASM_REWRITE_TAC[algebraic_closure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `L:lwt ring`; `c:C ring`; `i:kpt->lwt`; `ph:lwt->C`]
   EMBEDDED_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ph':C->lwt` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `L:lwt ring`; `i:kpt->lwt`; `D:(B->B)group`;
    `\(f:B->B) (y:lwt).
         adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
    `\(f:B->B) (x:lwt).
         if x IN ring_carrier L
         then adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers l) f W W x
         else x`;
    `d_inv:(lwt->lwt)->B->B`]
   LOCAL_EXTENSION_CLASS_FORMATION_ACTION) THEN
  ASM_REWRITE_TAC[zmodule] THEN
  ANTS_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `L:lwt ring`; `c:C ring`; `i:kpt->lwt`; `ph:lwt->C`;
    `ph':C->lwt`; `D:(B->B)group`;
    `\(f:B->B) (y:lwt).
         adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
    `\(f:B->B) (x:lwt).
         if x IN ring_carrier L
         then adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers l) f W W x
         else x`;
    `d_inv:(lwt->lwt)->B->B`;
    `\(g:C->C). @f. f IN group_carrier (D:(B->B)group) /\
                  !y. y IN ring_carrier L
                      ==> (ph:lwt->C)
                          (adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers l)
                            f W W y) =
                          g(ph y)`]
   BRAUER_INFLATION_EMBEDDED_ACTION_IMAGE) THEN
  ASM_REWRITE_TAC[zmodule] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM(fun gth ->
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th gth))) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`;
    `IMAGE (ph:lwt->C) (ring_carrier L)`] BRAUER_INFLATION_LEVEL) THEN
  ASM_REWRITE_TAC[zmodule] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[locu_class] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:((num->B->B)->lwt)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `L:lwt ring`; `c:C ring`; `i:kpt->lwt`; `ph:lwt->C`;
    `ph':C->lwt`; `D:(B->B)group`;
    `\(f:B->B) (y:lwt).
         adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
    `\(f:B->B) (x:lwt).
         if x IN ring_carrier L
         then adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers l) f W W x
         else x`;
    `d_inv:(lwt->lwt)->B->B`;
    `\(g:C->C). @f. f IN group_carrier (D:(B->B)group) /\
                  !y. y IN ring_carrier L
                      ==> (ph:lwt->C)
                          (adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers l)
                            f W W y) =
                          g(ph y)`;
    `u:((num->B->B)->lwt)->bool`]
   BRAUER_INFLATION_EMBEDDED_ACTION) THEN
  ASM_REWRITE_TAC[zmodule] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:C->C`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`D:(B->B)group`; `galois_group (K:kpt ring,L:lwt ring) (i:kpt->lwt)`;
    `zmodule(unit_group(L:lwt ring))`;
    `\(f:B->B) (y:lwt).
         adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
    `\(f:lwt->lwt) (x:lwt). f x`;
    `\(f:B->B) (x:lwt).
         if x IN ring_carrier L
         then adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers l) f W W x
         else x`;
    `d_inv:(lwt->lwt)->B->B`; `2`]
   GROUP_COHOMOLOGY_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; ZMODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[zmodule] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[ring_unit];
    REWRITE_TAC[zmodule] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`K:kpt ring`; `L:lwt ring`; `i:kpt->lwt`]
    LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `du = group_compatible_cohomology_map
          (galois_group (K:kpt ring,L:lwt ring) (i:kpt->lwt))
          (unit_group L,(\n x. group_zpow (unit_group L) x n))
          (\f x. f x) 2 (d_inv:(lwt->lwt)->B->B) (\x. x)
          (u:((num->B->B)->lwt)->bool)` THEN
  SUBGOAL_THEN
   `du IN group_carrier
           (relative_brauer_group (K:kpt ring,L:lwt ring) (i:kpt->lwt))`
  ASSUME_TAC THENL
   [EXPAND_TAC "du" THEN
    REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM o
      check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
            "module_isomorphism" &&
            can (find_term (fun t -> is_var t && fst(dest_var t) = "d_inv"))
                (concl th)
        with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:kpt ring`; `L:lwt ring`; `c:C ring`; `i:kpt->lwt`; `ph:lwt->C`;
    `ph':C->lwt`; `du:((num->lwt->lwt)->lwt)->bool`]
   LOCAL_EXTENSION_FUNDAMENTAL_CLASS_BRAUER) THEN
  ASM_REWRITE_TAC[zmodule] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `local_extension_fundamental_class (K:kpt ring,L:lwt ring) (i:kpt->lwt) IN
    group_carrier(FST(group_cohomology (galois_group(K,L) i)
       (unit_group L,(\n x. group_zpow (unit_group L) x n))
       (\f x. f x) 2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `local_extension_fundamental_class
       (K:kpt ring,L:lwt ring) (i:kpt->lwt) IN
      group_carrier(relative_brauer_group (K,L) i)` THEN
    REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "du" THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN EXPAND_TAC "du" THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A class has the data of the texts exactly if it is locu_class; and then   *)
(* it has them with the same Frobenius coset and every nonzero uniformizer.  *)
(* A carry class of zero is the class of no cocycle of units, so the data    *)
(* with t = 0 exist only for the trivial decomposition group.                *)
(* ------------------------------------------------------------------------- *)

let LOCU_BRIDGE = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph u. number_field k /\ number_field
   l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) ==>
   (locu_carry (k,l) h P W (c,ph) u <=> u = locu_class (k,l) h P W) /\ (!s t
   t0. locu_data (k,l) h P W (c,ph) u s t /\ t0 IN P /\ ideal_valuation
   (ring_of_integers k) P (ideal_generated (ring_of_integers k) {t0}) = 1 /\
   ~(t0 = ring_0 k) ==> locu_class_eq (k,l) h P W (c,ph) u s t0)`,
  REWRITE_TAC[locu_h2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`;
                `ph:lwt->C`]
    LOCU_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[locu_carry; locu_data; locu_class_eq] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "local_residue_field")) (concl th))) THEN
  REWRITE_TAC[GSYM local_unramified_extension; GSYM group_cohomology_class;
              GSYM zmodule] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`]
    LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `u:((num->B->B)->lwt)->bool` o
    CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`] LOCU_MAIN) THEN
  ASM_REWRITE_TAC[locu_h2; locu_map] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `u:((num->B->B)->lwt)->bool` (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_THEN(LABEL_TAC "eqv") THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
     THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) P W` THEN
  ABBREV_TAC
   `n = CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
                             (h:A->B) W))` THEN
  SUBGOAL_THEN
   `algebraic_closure (K:kpt ring,c:C ring) ((ph:lwt->C) o (i:kpt->lwt)) /\
    0 < n`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_closure; LT_NZ] THEN
    ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`]
    LOCAL_FROBENIUS_LIFT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z:C->C`) THEN
  MP_TAC(ISPECL [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`;
                 `n:num`; `z:C->C`] LOCAL_UNRAMIFIED_LEVEL_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s:(C->C)->bool` (X_CHOOSE_THEN `t:A`
        STRIP_ASSUME_TAC)) THEN
      ASM_CASES_TAC `t = ring_0 (k:A ring)` THENL
       [ASM_CASES_TAC `n = 1` THENL
         [MP_TAC(ISPECL
           [`integer_ring`;
            `decomposition_group(k:A ring,l:B ring) (h:A->B) W`;
            `(unit_group
               (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) W)),
              \n x. group_zpow
                     (unit_group
                       (fraction_ring(adic_completion_ring
                         (ring_of_integers l) W))) x n)`;
            `\(f:B->B) (y:lwt).
                adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
            `2`; `u:((num->B->B)->lwt)->bool`]
           GROUP_COHOMOLOGY_POW_CARD) THEN
          MP_TAC(ISPECL
           [`integer_ring`;
            `decomposition_group(k:A ring,l:B ring) (h:A->B) W`;
            `(unit_group
               (fraction_ring(adic_completion_ring
                 (ring_of_integers (l:B ring)) W)),
              \n x. group_zpow
                     (unit_group
                       (fraction_ring(adic_completion_ring
                         (ring_of_integers l) W))) x n)`;
            `\(f:B->B) (y:lwt).
                adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
            `2`; `locu_class (k:A ring,l:B ring) (h:A->B) P W`]
           GROUP_COHOMOLOGY_POW_CARD) THEN
          ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `t = ring_0 (k:A ring)`)) THEN
        SUBGOAL_THEN
         `adic_completion_ring_map (ring_of_integers (k:A ring)) P (ring_0 k) =
          ring_0 (adic_completion_ring (ring_of_integers k) P)`
        SUBST_ALL_TAC THENL
         [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
            RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
          ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
          DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
          REWRITE_TAC[RING_OF_INTEGERS];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) P)
            {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
            (ring_0 (adic_completion_ring (ring_of_integers k) P)) =
          ring_0 (K:kpt ring)`
        SUBST_ALL_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
            MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
            check (fun th ->
              try fst(dest_const(fst(strip_comb(concl th)))) =
                  "ring_isomorphism" with Failure _ -> false)) THEN
          REWRITE_TAC[LOCAL_INTEGERS_OPERATIONS];
          ALL_TAC] THEN
        SUBGOAL_THEN `(ph:lwt->C) ((i:kpt->lwt) (ring_0 K)) = ring_0 c`
        SUBST_ALL_TAC THENL
         [SUBGOAL_THEN
           `ring_homomorphism
             (K:kpt ring,
              fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring)) W)) i`
          MP_TAC THENL
           [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                          RING_MONOMORPHISM_IMP_HOMOMORPHISM];
            DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0)] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
          ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`;
          `n:num`; `s:(C->C)->bool`; `z:C->C`] LOCAL_FROBENIUS_COSET) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        MP_TAC(ISPECL
         [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`; `n:num`]
         LOCAL_UNRAMIFIED_EXTENSION) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        MP_TAC(ISPECL
         [`(ph:lwt->C) o (i:kpt->lwt)`; `K:kpt ring`; `c:C ring`;
          `ring_carrier(local_unramified_extension
             (K:kpt ring,c:C ring) ((ph:lwt->C) o (i:kpt->lwt)) n)`;
          `right_coset
             (galois_group(K:kpt ring,c:C ring) ((ph:lwt->C) o (i:kpt->lwt)))
             (group_carrier
               (galois_group(local_unramified_extension (K,c) (ph o i) n,c)
                  I))
             (z:C->C)`]
         GALOIS_GROUP_LEVEL_CARRY_ZERO_NOT_CLASS) THEN
        SUBGOAL_THEN
         `subfield_generated (c:C ring)
            (ring_carrier(local_unramified_extension
              (K:kpt ring,c:C ring) ((ph:lwt->C) o (i:kpt->lwt)) n)) =
          local_unramified_extension (K,c) (ph o i) n`
        SUBST1_TAC THENL
         [REWRITE_TAC[local_unramified_extension;
                      SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
          ALL_TAC] THEN
        REWRITE_TAC[GSYM group_cohomology_class; GSYM zmodule] THEN
        ASM_SIMP_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          is_eq(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "group_continuous_inflation"))
              (concl th))) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`; `n:num`;
          `s:(C->C)->bool`;
          `ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) P)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) P) a}
            (adic_completion_ring_map (ring_of_integers k) P t)`]
         LOCAL_BRAUER_CLASS_COSET) THEN
        ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        REMOVE_THEN "eqv" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      REMOVE_THEN "eqv" (fun th ->
        FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM th])) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `right_coset (galois_group(K:kpt ring,c:C ring) ((ph:lwt->C) o
         (i:kpt->lwt)))
          (group_carrier
            (galois_group(local_unramified_extension (K,c) (ph o i) n,c) I))
          (z:C->C)` THEN
      EXISTS_TAC `t:A` THEN
      SUBGOAL_THEN
       `!g x. g IN right_coset
                    (galois_group(K:kpt ring,c:C ring) ((ph:lwt->C) o
                      (i:kpt->lwt)))
                    (group_carrier
                      (galois_group(local_unramified_extension (K,c) (ph o i)
                        n,
                                    c) I))
                    (z:C->C) /\
              x IN ring_carrier c /\
              ring_pow c x
                (CARD(ring_carrier(local_residue_field K)) EXP n - 1) =
              ring_1 c
              ==> g x = ring_pow c x (CARD(ring_carrier(local_residue_field
                K)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_FROBENIUS_COSET_ACTION THEN
        MAP_EVERY EXISTS_TAC
         [`(ph:lwt->C) o (i:kpt->lwt)`; `n:num`; `z:C->C`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`; `n:num`;
        `right_coset (galois_group(K:kpt ring,c:C ring) ((ph:lwt->C) o
          (i:kpt->lwt)))
          (group_carrier
            (galois_group(local_unramified_extension (K,c) (ph o i) n,c) I))
          (z:C->C)`;
        `ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) P)
          {a | ring_regular
                (adic_completion_ring (ring_of_integers k) P) a}
          (adic_completion_ring_map (ring_of_integers k) P t)`]
       LOCAL_BRAUER_CLASS_COSET) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:(C->C)->bool`; `t:A`; `t0:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`K:kpt ring`; `c:C ring`; `(ph:lwt->C) o (i:kpt->lwt)`; `n:num`;
      `s:(C->C)->bool`;
      `ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) P)
        {a | ring_regular
              (adic_completion_ring (ring_of_integers k) P) a}
        (adic_completion_ring_map (ring_of_integers k) P t0)`]
     LOCAL_BRAUER_CLASS_COSET) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
           "group_continuous_compatible_cohomology_map"
       with Failure _ -> false))) THEN
    REMOVE_THEN "eqv" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o fst o EQ_IMP_RULE o
      check (is_iff o concl)) THEN
    MAP_EVERY EXISTS_TAC [`s:(C->C)->bool`; `t:A`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The texts.                                                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FUNDAMENTAL_CLASS_EXISTS =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph. number_field k /\ number_field l
   /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) ==> ?u. prime_ideal (ring_of_integers k) P
   /\ ~(P = {ring_0 k}) /\ prime_ideal (ring_of_integers l) W /\ IMAGE h P
   SUBSET W /\ algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `locu_class (k:A ring,l:B ring) (h:A->B) P W` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`] LOCU_MAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`;
                `locu_class (k:A ring,l:B ring) (h:A->B) P W`]
    LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;

let LOCAL_FUNDAMENTAL_CLASS_UNIQUE_CROSS =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph u (c':D ring) ph' u'. number_field
   k /\ number_field l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l)
   h /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
   prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u /\ prime_ideal (ring_of_integers k) P /\
   ~(P = {ring_0 k}) /\ prime_ideal (ring_of_integers l) W /\ IMAGE h P
   SUBSET W /\ algebraically_closed_field c' /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c') ph' /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c') (ph' o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u' IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c',ph') u' ==> u' = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `W:B->bool`; `c:C ring`; `ph:lwt->C`;
                 `u:((num->B->B)->lwt)->bool`] LOCU_BRIDGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `W:B->bool`; `c':D ring`; `ph':lwt->D`;
                 `u':((num->B->B)->lwt)->bool`] LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC));;

let LOCAL_FUNDAMENTAL_CLASS_GENERATES =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph u. number_field k /\ number_field
   l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u ==> group_carrier(locu_h2 (k,l) h W)
   HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h W)) /\
   subgroup_generated (locu_h2 (k,l) h W) {u} = locu_h2 (k,l) h W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`;
                `u:((num->B->B)->lwt)->bool`] LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`] LOCU_MAIN) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;

let LOCAL_FUNDAMENTAL_CLASS_STRUCTURE =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph u S. number_field k /\
   number_field l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\
   prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u /\ S subgroup_of decomposition_group(k,l)
   h W ==> trivial_group(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 1)) /\
   group_carrier(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) HAS_SIZE CARD S /\
   subgroup_generated (FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2))
   {group_cohomology_restriction (decomposition_group(k,l) h W) S
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2 u} =
   FST(group_cohomology (subgroup_generated (decomposition_group(k,l) h W)
   S) (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`;
                `u:((num->B->B)->lwt)->bool`] LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`] LOCU_MAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(B->B)->bool` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]));;

let LOCAL_FUNDAMENTAL_CLASS_DATA_NONZERO =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph u s t. number_field k /\
   number_field l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\
   prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_data (k,l) h P W (c,ph) u s t ==> ?t0:A. t0 IN P /\ ideal_valuation
   (ring_of_integers k) P (ideal_generated (ring_of_integers k) {t0}) = 1 /\
   ~(t0 = ring_0 k) /\ locu_class_eq (k,l) h P W (c,ph) u s t0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t0:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:lwt->C`;
                `u:((num->B->B)->lwt)->bool`] LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN EXISTS_TAC `t:A` THEN
  ASM_REWRITE_TAC[]));;

let LOCAL_GALOIS_DECOMPOSITION_COHOMOLOGY_2_INFLATION =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph. number_field k /\ number_field l
   /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) ==> (!u. u IN group_carrier(locu_h2 (k,l) h
   W) ==> locu_map (k,l) h P W (c,ph) u IN IMAGE (group_continuous_inflation
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (krull_topology(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x) 2) (group_carrier(FST(group_cohomology (quotient_group
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (subgroup_generated (unit_group c) (group_invariants
   (subgroup_generated (galois_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) P),c) (ph o adic_completion_field_hom
   (ring_of_integers k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x)),\n x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f
   x)) 2)))) /\ (!y. y IN group_carrier(FST(group_cohomology (quotient_group
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (subgroup_generated (unit_group c) (group_invariants
   (subgroup_generated (galois_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) P),c) (ph o adic_completion_field_hom
   (ring_of_integers k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x)),\n x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f
   x)) 2)) ==> ?u. u IN group_carrier(locu_h2 (k,l) h W) /\ locu_map (k,l) h
   P W (c,ph) u = group_continuous_inflation
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (krull_topology(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x) 2 y) /\ (!u u'. u IN group_carrier(locu_h2 (k,l) h W) /\ u' IN
   group_carrier(locu_h2 (k,l) h W) /\ locu_map (k,l) h P W (c,ph) u =
   locu_map (k,l) h P W (c,ph) u' ==> u = u')`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LOCU_MAIN) THEN
  DISCH_THEN(MP_TAC o funpow 5 CONJUNCT2) THEN
  MATCH_ACCEPT_TAC(SET_RULE
   `IMAGE (f:X->Y) s = IMAGE (g:Z->Y) t /\ p
    ==> (!u. u IN s ==> f u IN IMAGE g t) /\
        (!y. y IN t ==> ?u. u IN s /\ f u = g y) /\ p`)));;

remove_type_abbrev "kpt";;
remove_type_abbrev "lwt";;

(* ------------------------------------------------------------------------- *)
(* The text on towers. For number fields k -> l -> l' and primes P under W   *)
(* under W', a map r of the Galois group of l' over k to that of l over k    *)
(* with s(j y) = j(r s y) is a homomorphism, maps D_W' into D_W and is       *)
(* compatible with the completed actions. The image of a class with the data *)
(* for (l,W) along r and the completion L_W -> L'_W' is the class with the   *)
(* data for (l',W') to the power of the local degree [L'_W':L_W]             *)
(* (LOCAL_FUNDAMENTAL_CLASS_TOWER): both classes are locu_class, so their    *)
(* images in the Brauer group of K_P, taken in one closure, are the classes  *)
(* of invariant 1/|D_W| and 1/|D_W'|; the first image is also the image of   *)
(* the class along r and the completion, since the restriction maps compose; *)
(* the class of invariant 1/|D_W| is the class of invariant 1/|D_W'| to the  *)
(* power |D_W'| / |D_W|, the number of elements of D_W' that r sends to the  *)
(* identity; and the map into the Brauer group is injective.                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TOWER_DECOMPOSITION_RESTRICTION = prove
 (`!k:A ring l:B ring h P W (l':D ring) j W' r.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        prime_ideal (ring_of_integers l') W' /\ IMAGE j W SUBSET W' /\
        (!s y. s IN group_carrier
         (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ y IN
         ring_carrier l ==> s(j y) = j(r s y)) /\
        (!s. s IN group_carrier
         (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==> r s
         IN group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
        ==> group_homomorphism((galois_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B))),(
                      galois_group(k:A ring,l:B ring) (h:A->B))) r /\
            group_homomorphism((decomposition_group(k:A ring,l':D ring)
                          ((j:B->D) o (h:A->B)) (W':D->bool)),(
                          decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool))) r /\
            (!s y. s IN group_carrier (
                   decomposition_group(k:A ring,l':D ring)
                   ((j:B->D) o (h:A->B)) (W':D->bool)) /\ y IN
             ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))
                   ==> (adic_completion_field_hom (ring_of_integers
                              (l:B ring),ring_of_integers (l':D ring))
                        (j:B->D) (W:B->bool) (W':D->bool))(
                           adic_completion_field_hom (ring_of_integers
                                 (l:B ring),ring_of_integers l)
                           ((r:(D->D)->B->B) s) (W:B->bool) W y) =
                     adic_completion_field_hom
                     (ring_of_integers (l':D ring),ring_of_integers l')
                     (s:D->D) (W':D->bool) W' ((adic_completion_field_hom
                                 (ring_of_integers
                                  (l:B ring),ring_of_integers (l':D ring))
                                 (j:B->D) (W:B->bool) (W':D->bool)) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "rj") (LABEL_TAC "rg"))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `l':D ring`; `j:B->D`; `W':D->bool`]
    LOCAL_TOWER_COMPLETION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring) /\
    ring_monomorphism(l,l') (j:B->D) /\
                ring_monomorphism((ring_of_integers (l:B ring)),(
                              ring_of_integers (l':D ring))) (j:B->D) /\
                ring_carrier (ring_of_integers (l:B ring)) SUBSET
                  ring_carrier l /\ (W:B->bool) SUBSET ring_carrier
                  (ring_of_integers (l:B ring)) /\
                (W':D->bool) SUBSET ring_carrier (ring_of_integers (l':D ring))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_OF_INTEGERS_SUBSET] THEN
    SUBGOAL_THEN `ring_monomorphism(l:B ring,l':D ring) j` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ASM_SIMP_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS]] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN MATCH_MP_TAC
      PRIME_IMP_RING_IDEAL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s y. s IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ y IN
    ring_carrier l ==> (r:(D->D)->B->B) s y IN ring_carrier l`
    (LABEL_TAC "rl") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
            (ASSUME `(s:D->D) IN group_carrier
             (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
      SPEC `s:D->D`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s1 s2. s1 IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ s2 IN
    group_carrier (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))
                        ==> (r:(D->D)->B->B) ((s1:D->D) o s2) = r s1 o r
                          s2` (LABEL_TAC "rmul") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
    `y:B` THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `((s1:D->D) o s2) IN group_carrier
      (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`(galois_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)))`; `s1:D->D`; `s2:D->D`]
            GROUP_MUL) THEN ASM_REWRITE_TAC[GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `(r:(D->D)->B->B)
                  ((s1:D->D) o s2) y`; `(r:(D->D)->B->B) s1 (r s2 y)`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "rj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
                                (ASSUME `((s1:D->D) o s2) IN group_carrier
                                 (galois_group(k:A ring,l':D ring)
                                  ((j:B->D) o (h:A->B)))`)
        (ASSUME `(y:B) IN ring_carrier l`)))]) THEN
      ASM_SIMP_TAC[o_THM];
      SUBGOAL_THEN `!s. s IN group_carrier
        (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==>
        (r:(D->D)->B->B) s y = y` (fun th -> ASM_SIMP_TAC[th]) THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
              (ASSUME `(s:D->D) IN group_carrier
               (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`)
              o
        SPEC `s:D->D`) THEN
      REWRITE_TAC[permutes] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism((galois_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B))),(galois_group(k:A ring,l:B ring)
                (h:A->B))) (r:(D->D)->B->B)` (LABEL_TAC "rhom") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [USE_THEN "rg" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
      USE_THEN "rmul" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> (s:D->D) IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ IMAGE s W'
    = W'`
    (LABEL_TAC "dw2") THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==> !y. y IN
    ring_carrier (ring_of_integers (l:B ring)) ==> (r:(D->D)->B->B) s y IN
    ring_carrier (ring_of_integers (l:B ring))`
    (LABEL_TAC "rok") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rg"
      (MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM o
      C MP (ASSUME `(s:D->D) IN group_carrier
            (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
        SPEC `s:D->D`) THEN
    REWRITE_TAC[ring_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> IMAGE ((r:(D->D)->B->B) s) W SUBSET W`
    (LABEL_TAC "rsub") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `s:D->D`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:B` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier (ring_of_integers (l:B ring))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `W:B->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "rok" (MATCH_MP_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (galois_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)))`) o SPEC `s:D->D`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
                                (ASSUME `(s:D->D) IN group_carrier
                                 (galois_group(k:A ring,l':D ring)
                                  ((j:B->D) o (h:A->B)))`)
        (MATCH_MP (SET_RULE `!x:B. s SUBSET t /\ x IN s ==> x IN t`)
         (CONJ (ASSUME `ring_carrier (ring_of_integers (l:B ring)) SUBSET
                ring_carrier l`)
          (ASSUME `(w:B) IN ring_carrier (ring_of_integers (l:B ring))`)
              ))))]) THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> concl th = `IMAGE (s:D->D) W' = W'`)) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> (r:(D->D)->B->B) s IN group_carrier
    (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))`
    (LABEL_TAC "rdw") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `s:D->D`) THEN
    SUBGOAL_THEN `inverse (s:D->D) IN group_carrier (
            decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
            (W':D->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool))`; `s:D->D`]
            GROUP_INV) THEN ASM_REWRITE_TAC[
            CONJUNCT1(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))]; ALL_TAC]
       THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `inverse (s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o
      SPEC `inverse (s:D->D)`) THEN
    SUBGOAL_THEN `(r:(D->D)->B->B) (inverse s) = inverse (r s)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(galois_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)))`;
                  `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                  `(r:(D->D)->B->B)`] GROUP_HOMOMORPHISM_INV) THEN
      USE_THEN "rhom" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPEC `s:D->D`) THEN
        ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
      ALL_TAC] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "rg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "rsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rsub" (MP_TAC o C MP (ASSUME `inverse (s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `inverse (s:D->D)`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
            (ASSUME `(s:D->D) IN group_carrier
             (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
      SPEC `s:D->D`) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN DISCH_TAC THEN
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    EXISTS_TAC `inverse ((r:(D->D)->B->B) s) (w:B)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rhom" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [USE_THEN "rdw" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))] THEN
      MAP_EVERY X_GEN_TAC [`x:D->D`; `y:D->D`] THEN STRIP_TAC THEN
    USE_THEN "rmul" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "dw2" (MP_TAC o C MP (ASSUME `(x:D->D) IN group_carrier
                  (decomposition_group(k:A ring,l':D ring)
                   ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `x:D->D`);
      USE_THEN "dw2" (MP_TAC o C MP (ASSUME `(y:D->D) IN group_carrier
                    (decomposition_group(k:A ring,l':D ring)
                     ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `y:D->D`)
          ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:D->D`; `y:(num->B->bool)#(num->B->bool)->bool`]
    THEN STRIP_TAC THEN
  USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                group_carrier (decomposition_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
          `s:D->D`) THEN
  USE_THEN "rdw" (MP_TAC o C MP (ASSUME `(s:D->D) IN group_carrier
                (decomposition_group(k:A ring,l':D ring)
                 ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `s:D->D`)
    THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(
          (ring_of_integers (l:B ring)),(ring_of_integers (l:B ring)))
    ((r:(D->D)->B->B) s) /\ ring_monomorphism(
          (ring_of_integers (l':D ring)),(ring_of_integers (l':D ring)))
    (s:D->D)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM THEN
      ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier (ring_of_integers (l:B ring)) /\
          (r:(D->D)->B->B) s x IN W} = W /\
                {x | x IN ring_carrier (ring_of_integers (l':D ring)) /\
                 (s:D->D) x IN W'} = W'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(SET_RULE `!(f:X->X) (R:X->bool) (I:X->bool).
                (!x y. x IN R /\ y IN R /\ f x = f y ==> x = y) /\ I
                  SUBSET R /\ IMAGE f I = I
                ==> {y | y IN R /\ f y IN I} = I`) THEN
                  ASM_REWRITE_TAC[ETA_AX] THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
                   `(ring_of_integers (l:B ring))`; `(r:(D->D)->B->B) s`;
                   `x:B`; `z:B`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:D`; `z:D`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(ring_of_integers (l':D ring))`;
                   `(ring_of_integers (l':D ring))`; `s:D->D`; `x:D`;
                   `z:D`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`; `(r:(D->D)->B->B) s`;
               `j:B->D`; `W:B->bool`; `W:B->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))
                          a})`; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC]
    THEN
  DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool`) THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`;
               `(ring_of_integers (l':D ring))`; `j:B->D`; `s:D->D`;
               `W:B->bool`; `W':D->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`; `(ring_fractionate
                         (adic_completion_ring
                          (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC]
    THEN
  DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool`) THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_EQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN CONV_TAC
    SYM_CONV THEN
  USE_THEN "rj" MATCH_MP_TAC THEN ASM SET_TAC[]);;

let LOCAL_FUNDAMENTAL_CLASS_TOWER =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
 (`!k:A ring l:B ring h P W (c:C ring) ph u (l':D ring) j W' (c':C ring) ph'
   u' r. number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
   galois_extension(k,l) h /\ number_field l' /\ ring_homomorphism(l,l') j
   /\ galois_extension(k,l') ((j:B->D) o h) /\ prime_ideal (ring_of_integers
   k) P /\ ~(P = {ring_0 k}) /\ prime_ideal (ring_of_integers l) W /\ IMAGE
   h P SUBSET W /\ algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u /\ prime_ideal (ring_of_integers k) P /\
   ~(P = {ring_0 k}) /\ prime_ideal (ring_of_integers l') W' /\ IMAGE (j o
   h) P SUBSET W' /\ algebraically_closed_field c' /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l') W'),c') ph' /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c') (ph' o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l') (j o h) P W') /\ u' IN group_carrier(locu_h2
   (k,l') (j o h) W') /\ locu_carry (k,l') (j o h) P W' (c',ph') u' /\ IMAGE
   j W SUBSET W' /\ (!s y. s IN group_carrier (galois_group(k,l') (j o h))
   /\ y IN ring_carrier l ==> s(j y) = j(r s y)) /\ (!s. s IN group_carrier
   (galois_group(k,l') (j o h)) ==> r s IN group_carrier(galois_group(k,l)
   h)) ==> group_compatible_cohomology_map (decomposition_group(k,l') (j o
   h) W') (unit_group (fraction_ring(adic_completion_ring (ring_of_integers
   l') W')),\n x. group_zpow (unit_group (fraction_ring(adic_completion_ring
   (ring_of_integers l') W'))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l',ring_of_integers l') f W' W' y) 2 r
   (adic_completion_field_hom (ring_of_integers l,ring_of_integers l') j W
   W') u = group_pow (locu_h2 (k,l') (j o h) W') u' (CARD {s | s IN
   group_carrier (decomposition_group(k,l') (j o h) W') /\ r s = I})`,
  PURE_REWRITE_TAC[locu_h2] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(LABEL_TAC "rg" o check (fun th -> is_forall(concl th) &&
                free_in `(r:(D->D)->B->B)` (concl th) &&
    (try fst(dest_var(fst(dest_forall(concl th)))) = "s" &&
     not(is_forall(snd(dest_forall(concl th)))) with Failure _ -> false)))
      THEN
  FIRST_X_ASSUM(LABEL_TAC "rj" o check (fun th -> is_forall(concl th) &&
                free_in `(r:(D->D)->B->B)` (concl th) &&
    (try is_forall(snd(dest_forall(concl th))) with Failure _ -> false))) THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l':D ring)
    ((j:B->D) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `l':D ring`; `j:B->D`; `W':D->bool`]
    LOCAL_TOWER_COMPLETION) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `l':D ring`; `j:B->D`; `W':D->bool`;
                 `(r:(D->D)->B->B)`] LOCAL_TOWER_DECOMPOSITION_RESTRICTION) THEN
  ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rhom")
    (CONJUNCTS_THEN2 (LABEL_TAC "rhomd") (LABEL_TAC "rcmp")))] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c:C ring`;
               `ph:((num->B->bool)#(num->B->bool)->bool)->C`]
         LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
          (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
               `P:A->bool`; `W':D->bool`; `c':C ring`;
               `ph':((num->D->bool)#(num->D->bool)->bool)->C`]
         LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
          (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
  SUBGOAL_THEN `field_extension((fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))),(
                fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))))
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (P:A->bool) (W:B->bool)) /\ field_extension((fraction_ring(
                      adic_completion_ring (ring_of_integers (k:A ring))
                      (P:A->bool))),(fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))))
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
     ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
                    `finite_extension((fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring))
                                    (P:A->bool))),(fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                    (W:B->bool)))) (
                        adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool))`));
      FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
                      `finite_extension((fraction_ring(
                                      adic_completion_ring
                                      (ring_of_integers (k:A ring))
                                      (P:A->bool))),(fraction_ring(
                                      adic_completion_ring
                                      (ring_of_integers (l':D ring))
                                      (W':D->bool)))) (
                          adic_completion_field_hom (ring_of_integers
                                (k:A ring),ring_of_integers (l':D ring))
                          ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))`))
          ] THEN
    SIMP_TAC[finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension((fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))),(
                fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))))
    (adic_completion_field_hom
     (ring_of_integers (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
     (W:B->bool) (W':D->bool)) /\ field_extension((fraction_ring(
                      adic_completion_ring (ring_of_integers (l':D ring))
                      (W':D->bool))),(c':C ring))
    (ph':((num->D->bool)#(num->D->bool)->bool)->C) /\
                field_extension(k:A ring,l:B ring) h /\
                  field_extension(l:B ring,l':D ring) j`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
    REWRITE_TAC[field_extension] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
            NUMBER_FIELD_IMP_FIELD] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
                (j:B->D) (W:B->bool) (W':D->bool)) o (
                adic_completion_field_hom
                (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                (h:A->B) (P:A->bool) (W:B->bool))) (ring_carrier
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool)))) = IMAGE
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
     ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)) (ring_carrier
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool))))` ASSUME_TAC
    THENL
   [MATCH_MP_TAC(SET_RULE `!(f:X->Y) g s. (!x. x IN s ==> f x = g x) ==>
          IMAGE f s = IMAGE g s`) THEN
    REWRITE_TAC[o_THM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension((fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))),(
                fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))))
    ((adic_completion_field_hom
      (ring_of_integers (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
      (W:B->bool) (W':D->bool)) o (adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) (P:A->bool) (W:B->bool)))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `(fraction_ring(
                adic_completion_ring (ring_of_integers (l:B ring))
                (W:B->bool)))` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension((fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))),(
                fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))))
    (adic_completion_field_hom
     (ring_of_integers (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
     (W:B->bool) (W':D->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_field_hom (ring_of_integers
                           (k:A ring),ring_of_integers (l:B ring))
                     (h:A->B) (P:A->bool) (W:B->bool))`; `(
                      adic_completion_field_hom (ring_of_integers
                            (l:B ring),ring_of_integers (l':D ring))
                      (j:B->D) (W:B->bool) (W':D->bool))`; `(fraction_ring(
                            adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (l':D ring)) (W':D->bool)))`]
          FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`(adic_completion_field_hom (ring_of_integers
                           (l:B ring),ring_of_integers (l':D ring))
                     (j:B->D) (W:B->bool) (W':D->bool)) o (
                       adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l:B ring))
                       (h:A->B) (P:A->bool) (W:B->bool))`; `(
                       adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l':D ring))
                       ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (l':D ring)) (W':D->bool)))`]
           FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension((fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))),(c':C
                ring)) ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
          (adic_completion_field_hom
           (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
           (j:B->D) (W:B->bool) (W':D->bool)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_field_hom (ring_of_integers
                           (l:B ring),ring_of_integers (l':D ring))
                     (j:B->D) (W:B->bool) (W':D->bool))`;
                `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) (W:B->bool)))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (l':D ring)) (W':D->bool)))`;
                `(c':C ring)`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`(adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l':D ring))
                       ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))`;
                   `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(c':C ring)`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(l:B ring,l':D ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN MAP_EVERY EXISTS_TAC
    [`h:A->B`; `k:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `W:B->bool`;
               `W':D->bool`; `c':C ring`;
               `ph':((num->D->bool)#(num->D->bool)->bool)->C`]
         LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
          (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
  SUBGOAL_THEN `{s | s IN group_carrier (
                decomposition_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B)) (W':D->bool)) /\ (r:(D->D)->B->B) s
          = I} = group_carrier
    (decomposition_group(l:B ring,l':D ring) (j:B->D) (W':D->bool))`
    (LABEL_TAC "kerd") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:D->D` THEN
    REWRITE_TAC[IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
    ASM_CASES_TAC `IMAGE (s:D->D) W' = W'` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
        check (fun th -> aconv (concl th) `(s:D->D) IN group_carrier
               (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`))
          THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "rj" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME
                                `(s:D->D) IN group_carrier (
                                      galois_group(k:A ring,l':D ring)
                                      ((j:B->D) o (h:A->B)))`)
        (ASSUME `(y:B) IN ring_carrier l`))]) THEN ASM_REWRITE_TAC[I_THM];
      DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
        check (fun th -> aconv (concl th) `(s:D->D) IN
               group_carrier(galois_group(l:B ring,l':D ring) (j:B->D))`))
          THEN
      SUBGOAL_THEN `(s:D->D) IN group_carrier
        (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_GALOIS_GROUP; o_THM] THEN X_GEN_TAC `x:A` THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
                CONJUNCT1 o
          GEN_REWRITE_RULE I [ring_homomorphism] o check (fun th -> aconv
                  (concl th) `ring_homomorphism(k:A ring,l:B ring) h`))
            THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
        `y:B` THEN REWRITE_TAC[I_THM] THEN
      ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
       [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                    `(r:(D->D)->B->B) s y`; `y:B`]
              RING_MONOMORPHISM_INJECTIVE_EQ) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
            ASM_REWRITE_TAC[];
            USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
                    (ASSUME `(s:D->D) IN group_carrier (
                           galois_group(k:A ring,l':D ring)
                           ((j:B->D) o (h:A->B)))`) o
              SPEC `s:D->D`) THEN
            DISCH_THEN(fun th ->
                    REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
              FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          USE_THEN "rj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
                              (CONJ (ASSUME `(s:D->D) IN group_carrier
                                     (galois_group(k:A ring,l':D ring)
                                      ((j:B->D) o (h:A->B)))`)
            (ASSUME `(y:B) IN ring_carrier l`)))]) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
                (ASSUME `(s:D->D) IN group_carrier
                 (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`)
                o
          SPEC `s:D->D`) THEN
        REWRITE_TAC[permutes] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1)
          THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree((fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))),(
                fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))))
    (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
     ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)) =
                extension_degree((fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring))
                                    (P:A->bool))),(fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                    (W:B->bool)))) (
                        adic_completion_field_hom (ring_of_integers
                              (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (W:B->bool)) *
                    extension_degree((fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring))
                                    (W:B->bool))),(fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers (l':D ring))
                                    (W':D->bool)))) (
                        adic_completion_field_hom (ring_of_integers
                              (l:B ring),ring_of_integers (l':D ring))
                        (j:B->D) (W:B->bool) (W':D->bool))` MP_TAC THENL
   [MP_TAC(ISPECL [`(adic_completion_field_hom (ring_of_integers
                           (l:B ring),ring_of_integers (l':D ring))
                     (j:B->D) (W:B->bool) (W':D->bool)) o (
                      adic_completion_field_hom (ring_of_integers
                            (k:A ring),ring_of_integers (l:B ring))
                      (h:A->B) (P:A->bool) (W:B->bool))`; `(
                      adic_completion_field_hom (ring_of_integers
                            (k:A ring),ring_of_integers (l':D ring))
                      ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool)))`;
                `(fraction_ring(adic_completion_ring
                        (ring_of_integers (l':D ring)) (W':D->bool)))`]
          EXTENSION_DEGREE_EQ_IMAGE) THEN
    REWRITE_TAC[ASSUME `IMAGE ((adic_completion_field_hom (
                              ring_of_integers (l:B ring),ring_of_integers
                              (l':D ring)) (j:B->D) (W:B->bool)
                        (W':D->bool)) o (adic_completion_field_hom
                        (ring_of_integers (k:A ring),ring_of_integers
                         (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))
            (ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))) =
            IMAGE (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l':D ring))
                  ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))
            (ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))))`]
      THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC
      EXTENSION_DEGREE_TOWER_LAW THEN CONJ_TAC THEN FIRST_ASSUM
      ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier
          (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))
    /\ ~(CARD(group_carrier (decomposition_group(k:A ring,l:B ring)
                    (h:A->B) (W:B->bool))) = 0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `group_carrier
      (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))
      subgroup_of galois_group(k,l) (h:A->B)` ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier
            (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))
        ` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
            FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id
      (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))` THEN
      REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier
          (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))
    divides CARD(group_carrier (decomposition_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B)) (W':D->bool))) /\
                CARD(group_carrier (
                           decomposition_group(k:A ring,l':D ring)
                           ((j:B->D) o (h:A->B)) (W':D->bool))) DIV
                  CARD(group_carrier (
                             decomposition_group(k:A ring,l:B ring)
                             (h:A->B) (W:B->bool))) = CARD(group_carrier
                        (decomposition_group(l:B ring,l':D ring) (j:B->D)
                         (W':D->bool)))`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `CARD(group_carrier (
                  decomposition_group(k:A ring,l':D ring)
                  ((j:B->D) o (h:A->B)) (W':D->bool)))` && rhs(concl th)
      <> `CARD(group_carrier (decomposition_group(k:A ring,l':D ring)
                  ((j:B->D) o (h:A->B)) (W':D->bool)))`)) THEN
  USE_THEN "kerd" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `ring_monomorphism((fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))),(c':C
                ring)) ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
          (adic_completion_field_hom
           (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
           (j:B->D) (W:B->bool) (W':D->bool))) /\ algebraic_extension(
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o (
            adic_completion_field_hom
            (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
            (j:B->D) (W:B->bool) (W':D->bool))) o (
           adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) (P:A->bool) (W:B->bool)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `(
            fraction_ring(adic_completion_ring
                  (ring_of_integers (l':D ring)) (W':D->bool)))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `(
              (ph':((num->D->bool)#(num->D->bool)->bool)->C) o (
                    adic_completion_field_hom (ring_of_integers
                          (k:A ring),ring_of_integers (l':D ring))
                    ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))` THEN
        ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
    `c:C ring`; `(ph:((num->B->bool)#(num->B->bool)->bool)->C)`;
    `(u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool)`]
    LOCU_BRIDGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[locu_h2]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun ucl ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
      `c':C ring`; `((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
      (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool)))`] LOCU_MAIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool)` o el 4 o
      CONJUNCTS) THEN
    ANTS_TAC THENL [PURE_REWRITE_TAC[locu_h2] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> LABEL_TAC "e1" (PURE_REWRITE_RULE[locu_map] (EQ_MP
      (SYM th) ucl)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`; `P:A->bool`;
    `W':D->bool`; `c':C ring`;
    `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`;
    `(u':((num->D->D)->(num->D->bool)#(num->D->bool)->bool)->bool)`]
    LOCU_BRIDGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[locu_h2]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun ucl ->
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`; `P:A->bool`;
      `W':D->bool`; `c':C ring`;
      `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`] LOCU_MAIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(u':((num->D->D)->(num->D->bool)#(num->D->bool)->bool)->bool)` o el 4 o
      CONJUNCTS) THEN
    ANTS_TAC THENL [PURE_REWRITE_TAC[locu_h2] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> LABEL_TAC "e2" (PURE_REWRITE_RULE[locu_map] (EQ_MP
      (SYM th) ucl)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `c':C ring`; `(
                     (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                     (adic_completion_field_hom (ring_of_integers
                            (l:B ring),ring_of_integers (l':D ring))
                      (j:B->D) (W:B->bool) (W':D->bool)))`]
         LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2
                (LABEL_TAC "prof1") (CONJUNCTS_THEN2 (LABEL_TAC "disc1")
                      (CONJUNCTS_THEN2 (LABEL_TAC "profd1") (
                             CONJUNCTS_THEN2 (LABEL_TAC "discd1")
                             (CONJUNCTS_THEN2 (LABEL_TAC "hom1")
                              (CONJUNCTS_THEN2 (LABEL_TAC "cont1")
                               (CONJUNCTS_THEN2 (LABEL_TAC "modh1")
                                (CONJUNCTS_THEN2 (LABEL_TAC "cmp1")
                                 (CONJUNCTS_THEN2 (LABEL_TAC "rho01")
                                  (CONJUNCTS_THEN2 (LABEL_TAC "runiq1")
                                   (LABEL_TAC "actc1")))))))))))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
               `P:A->bool`; `W':D->bool`; `c':C ring`;
               `ph':((num->D->bool)#(num->D->bool)->bool)->C`]
         LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2
                (LABEL_TAC "prof2") (CONJUNCTS_THEN2 (LABEL_TAC "disc2")
                      (CONJUNCTS_THEN2 (LABEL_TAC "profd2") (
                             CONJUNCTS_THEN2 (LABEL_TAC "discd2")
                             (CONJUNCTS_THEN2 (LABEL_TAC "hom2")
                              (CONJUNCTS_THEN2 (LABEL_TAC "cont2")
                               (CONJUNCTS_THEN2 (LABEL_TAC "modh2")
                                (CONJUNCTS_THEN2 (LABEL_TAC "cmp2")
                                 (CONJUNCTS_THEN2 (LABEL_TAC "rho02")
                                  (CONJUNCTS_THEN2 (LABEL_TAC "runiq2")
                                   (LABEL_TAC "actc2")))))))))))] THEN
  ABBREV_TAC `rho1 = (\g. @f. f IN group_carrier
          (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)) /\
          !y. y IN ring_carrier (fraction_ring(adic_completion_ring
                      (ring_of_integers (l:B ring)) (W:B->bool))) ==>
          ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o (
                 adic_completion_field_hom (ring_of_integers
                       (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
                 (W:B->bool) (W':D->bool)))(adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l:B ring))
                f (W:B->bool) (W:B->bool) y) = g((
                      (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                      (adic_completion_field_hom (ring_of_integers
                             (l:B ring),ring_of_integers (l':D ring))
                       (j:B->D) (W:B->bool) (W':D->bool))) y))` THEN
    ABBREV_TAC `rho2 = (\g. @f. f IN group_carrier (
                decomposition_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B)) (W':D->bool)) /\ !y. y IN
          ring_carrier (fraction_ring(adic_completion_ring
                      (ring_of_integers (l':D ring)) (W':D->bool))) ==>
          (ph':((num->D->bool)#(num->D->bool)->bool)->C)(
                adic_completion_field_hom (ring_of_integers
                      (l':D ring),ring_of_integers (l':D ring)) f
                (W':D->bool) (W':D->bool) y) =
          g((ph':((num->D->bool)#(num->D->bool)->bool)->C) y))` THEN
  SUBGOAL_THEN `IMAGE (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                (adic_completion_field_hom (ring_of_integers
                       (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
                 (W:B->bool) (W':D->bool))) o (adic_completion_field_hom
                (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                (h:A->B) (P:A->bool) (W:B->bool))) (ring_carrier
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool)))) = IMAGE
    ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o (
           adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
           ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))) (ring_carrier
          (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool))))` ASSUME_TAC
    THENL
   [MATCH_MP_TAC(SET_RULE `!(f:X->Y) g s. (!x. x IN s ==> f x = g x) ==>
          IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_group((fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) =
    galois_group((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),c') ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))) /\
    krull_topology((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) =
    krull_topology((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),c') ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN ASM_REWRITE_TAC[krull_topology]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `IMAGE
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) (ring_carrier
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
    (P:A->bool)))) = IMAGE ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))) (ring_carrier
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
    (P:A->bool))))`; ASSUME `galois_group((fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) =
    galois_group((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),c') ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`; ASSUME
    `krull_topology((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) =
    krull_topology((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),c') ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`]) THEN
  SUBGOAL_THEN
    `(u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool) IN
    group_carrier(FST(group_continuous_cohomology (
                      decomposition_group(k:A ring,l:B ring) (h:A->B)
                      (W:B->bool)) (discrete_topology(group_carrier
                            (decomposition_group(k:A ring,l:B ring)
                             (h:A->B) (W:B->bool)))) (unit_group
                      (fraction_ring(adic_completion_ring
                             (ring_of_integers (l:B ring)) (W:B->bool)))
                        ,\n x. group_zpow (unit_group (fraction_ring(
                                        adic_completion_ring
                                        (ring_of_integers (l:B ring))
                                        (W:B->bool)))) x n) (\f y.
                      adic_completion_field_hom
                      (ring_of_integers (l:B ring),ring_of_integers l) f
                      (W:B->bool) W y) 2))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(
                      decomposition_group(k:A ring,l:B ring) (h:A->B)
                      (W:B->bool))`; `(unit_group (fraction_ring(
                                  adic_completion_ring
                                  (ring_of_integers (l:B ring))
                                  (W:B->bool))),\n x. group_zpow
                      (unit_group (fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring))
                                   (W:B->bool)))) x n)`; `(\f y.
                      adic_completion_field_hom
                      (ring_of_integers (l:B ring),ring_of_integers l) f
                      (W:B->bool) W y)`; `2:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY) THEN
    ANTS_TAC THENL
     [USE_THEN "discd1" (ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
            [discrete_group_module]);
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_compatible_cohomology_map (
                decomposition_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B)) (W':D->bool)) (unit_group
                (fraction_ring(adic_completion_ring
                       (ring_of_integers (l':D ring)) (W':D->bool))),\n x.
                group_zpow (unit_group (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l':D ring))
                                  (W':D->bool)))) x n) (\f y.
                adic_completion_field_hom
                (ring_of_integers (l':D ring),ring_of_integers l') f
                (W':D->bool) W' y) 2 (r:(D->D)->B->B) (
                adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
                (j:B->D) (W:B->bool) (W':D->bool))
          (u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool)) =
    (group_continuous_compatible_cohomology_map (
           decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
           (W':D->bool)) (discrete_topology(group_carrier (
                       decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool)))) (unit_group
           (fraction_ring(adic_completion_ring
                  (ring_of_integers (l':D ring)) (W':D->bool))),\n x.
           group_zpow (unit_group (fraction_ring(adic_completion_ring
                             (ring_of_integers (l':D ring)) (W':D->bool))))
           x n) (\f y. adic_completion_field_hom
           (ring_of_integers (l':D ring),ring_of_integers l') f
           (W':D->bool) W' y) 2 (r:(D->D)->B->B) (
           adic_completion_field_hom
           (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
           (j:B->D) (W:B->bool) (W':D->bool))
     (u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool))`
    (LABEL_TAC "infc") THENL
   [REWRITE_TAC[group_compatible_cohomology_map;
          group_continuous_compatible_cohomology_map] THEN
    MP_TAC(ISPECL [`integer_ring`; `(
                       decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool))`; `(unit_group
                       (fraction_ring(adic_completion_ring
                              (ring_of_integers (l':D ring)) (W':D->bool)))
                         ,\n x. group_zpow (unit_group (fraction_ring(
                                         adic_completion_ring
                                         (ring_of_integers (l':D ring))
                                         (W':D->bool)))) x n)`;
                 `(\f y. adic_completion_field_hom
                   (ring_of_integers (l':D ring),ring_of_integers l') f
                   (W':D->bool) W' y)`; `2:num`]
      GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY) THEN
    ANTS_TAC THENL
     [USE_THEN "discd2"
      (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module])
      THEN
      SIMP_TAC[group_module];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map((discrete_topology(group_carrier
                      (decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool)))),(
                  discrete_topology(group_carrier (
                            decomposition_group(k:A ring,l:B ring)
                            (h:A->B) (W:B->bool))))) (r:(D->D)->B->B) /\
                module_homomorphism integer_ring ((unit_group (
                                    fraction_ring(adic_completion_ring
                                          (ring_of_integers (l:B ring))
                                          (W:B->bool))),\n x. group_zpow
                              (unit_group (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (l:B ring))
                                          (W:B->bool)))) x n),(unit_group
                              (fraction_ring(adic_completion_ring
                                     (ring_of_integers (l':D ring))
                                     (W':D->bool))),\n x. group_zpow
                              (unit_group (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (l':D ring))
                                          (W':D->bool)))) x n))
                  (adic_completion_field_hom (ring_of_integers
                         (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
                   (W:B->bool) (W':D->bool)) /\ (!g x. g IN group_carrier
                        (decomposition_group(k:A ring,l':D ring)
                         ((j:B->D) o (h:A->B)) (W':D->bool)) /\ x IN
                        group_carrier(unit_group (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (l:B ring))
                                          (W:B->bool)))) ==> (
                              adic_completion_field_hom (ring_of_integers
                                    (l:B ring),ring_of_integers
                                    (l':D ring)) (j:B->D) (W:B->bool)
                              (W':D->bool))(adic_completion_field_hom
                              (ring_of_integers
                               (l:B ring),ring_of_integers l)
                              ((r:(D->D)->B->B) g) (W:B->bool) W x) =
                        adic_completion_field_hom
                        (ring_of_integers (l':D ring),ring_of_integers l')
                        g (W':D->bool) W' ((adic_completion_field_hom
                                    (ring_of_integers
                                     (l:B ring),ring_of_integers
                                     (l':D ring)) (j:B->D) (W:B->bool)
                                    (W':D->bool)) x))` STRIP_ASSUME_TAC
                  THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
            TOPSPACE_DISCRETE_TOPOLOGY] THEN
      USE_THEN "rhomd" (ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [group_homomorphism]);
      MATCH_MP_TAC RING_HOMOMORPHISM_UNIT_GROUP_MODULE THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN FIRST_ASSUM
        ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "rcmp" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:(num->B->bool)#(num->B->bool)->bool) IN
          group_carrier(unit_group (fraction_ring(adic_completion_ring
                          (ring_of_integers (l:B ring)) (W:B->bool))))`
        THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(decomposition_group(k:A ring,l:B ring)
                     (h:A->B) (W:B->bool))`; `(discrete_topology(
                           group_carrier (
                                 decomposition_group(k:A ring,l:B ring)
                                 (h:A->B) (W:B->bool))))`; `(unit_group
                     (fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool))),\n
                     x. group_zpow (unit_group (fraction_ring(
                                       adic_completion_ring
                                       (ring_of_integers (l:B ring))
                                       (W:B->bool)))) x n)`; `(\f y.
                     adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l) f
                     (W:B->bool) W y)`; `(
                     decomposition_group(k:A ring,l':D ring)
                     ((j:B->D) o (h:A->B)) (W':D->bool))`; `(
                       discrete_topology(group_carrier (
                                 decomposition_group(k:A ring,l':D ring)
                                 ((j:B->D) o (h:A->B)) (W':D->bool))))`;
               `(unit_group (fraction_ring(adic_completion_ring
                             (ring_of_integers (l':D ring)) (W':D->bool)))
                   ,\n x. group_zpow (unit_group (fraction_ring(
                                   adic_completion_ring
                                   (ring_of_integers (l':D ring))
                                   (W':D->bool)))) x n)`;
                 `(\f y. adic_completion_field_hom
                   (ring_of_integers (l':D ring),ring_of_integers l') f
                   (W':D->bool) W' y)`; `(galois_group((fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))),(c':C ring))
                         ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                          (adic_completion_field_hom (ring_of_integers
                                 (k:A ring),ring_of_integers (l':D ring))
                           ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
                     `; `(krull_topology((fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))),(c':C ring))
                         ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                          (adic_completion_field_hom (ring_of_integers
                                 (k:A ring),ring_of_integers (l':D ring))
                           ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
                     `; `(unit_group (c':C ring),\n x. group_zpow
                         (unit_group c') x n)`; `(\f x. (f:C->C) x)`;
                   `(r:(D->D)->B->B)`; `(adic_completion_field_hom
                         (ring_of_integers (l:B ring),ring_of_integers
                          (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))
                     `; `(rho2:(C->C)->D->D)`;
                   `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`;
                 `2:num`; `u:(
                         (num->B->B)->(num->B->bool)#(num->B->bool)->bool)
                     ->bool`]
                   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE)
                   THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; DISCH_THEN(LABEL_TAC "cmpz")] THEN
  MP_TAC(ISPECL [`integer_ring`; `(decomposition_group(k:A ring,l:B ring)
                     (h:A->B) (W:B->bool))`; `(discrete_topology(
                           group_carrier (
                                 decomposition_group(k:A ring,l:B ring)
                                 (h:A->B) (W:B->bool))))`; `(galois_group(
                           (fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring))
                                  (P:A->bool))),(c':C ring)) (
                           (ph':((num->D->bool)#(num->D->bool)->bool)->C)
                           o (adic_completion_field_hom (ring_of_integers
                                    (k:A ring),ring_of_integers
                                    (l':D ring)) ((j:B->D) o (h:A->B))
                              (P:A->bool) (W':D->bool))))`; `(
                       krull_topology((fraction_ring(adic_completion_ring
                                       (ring_of_integers (k:A ring))
                                       (P:A->bool))),(c':C ring))
                     ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                      (adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l':D ring))
                       ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))`;
               `(unit_group (fraction_ring(adic_completion_ring
                             (ring_of_integers (l:B ring)) (W:B->bool)))
                   ,\n x. group_zpow (unit_group (fraction_ring(
                                   adic_completion_ring
                                   (ring_of_integers (l:B ring))
                                   (W:B->bool)))) x n)`; `(\f y.
                     adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l) f
                     (W:B->bool) W y)`; `(unit_group (c':C ring),\n x.
                     group_zpow (unit_group c') x n)`;
                 `(\f x. (f:C->C) x)`; `(rho1:(C->C)->B->B)`;
                   `(r:(D->D)->B->B) o (rho2:(C->C)->D->D)`; `(
                         (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                         (adic_completion_field_hom (ring_of_integers
                                (l:B ring),ring_of_integers (l':D ring))
                          (j:B->D) (W:B->bool) (W':D->bool)))`;
                   `((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                     (adic_completion_field_hom (ring_of_integers
                            (l:B ring),ring_of_integers (l':D ring))
                      (j:B->D) (W:B->bool) (W':D->bool)))`; `2:num`;
                   `u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)
                     ->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN X_GEN_TAC `(g:C->C)` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "runiq1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rho02" (STRIP_ASSUME_TAC o C MP (ASSUME `(g:C->C) IN
                  group_carrier (galois_group((fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers (k:A ring))
                                          (P:A->bool))),(c':C ring))
                        ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                         (adic_completion_field_hom (ring_of_integers
                                (k:A ring),ring_of_integers (l':D ring))
                          ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
                    `) o SPEC `(g:C->C)`) THEN
    CONJ_TAC THENL
     [USE_THEN "rhomd"
      (MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `(y:(num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC
      THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "rcmp" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ (ASSUME
                              `(rho2:(C->C)->D->D) (g:C->C) IN
                              group_carrier (decomposition_group(k:A
                                          ring,l':D ring)
                                    ((j:B->D) o (h:A->B)) (W':D->bool))`)
      (ASSUME `(y:(num->B->bool)#(num->B->bool)->bool) IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
              (W:B->bool)))`))]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1
            o GEN_REWRITE_RULE I [ring_homomorphism] o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> aconv (concl th) `ring_monomorphism((fraction_ring(
                               adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))
                     ,(fraction_ring(adic_completion_ring
                             (ring_of_integers (l':D ring)) (W':D->bool))))
             (adic_completion_field_hom
              (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
              (j:B->D) (W:B->bool) (W':D->bool))`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "eqz")] THEN
  SUBGOAL_THEN `(group_continuous_compatible_cohomology_map (galois_group(
                      (fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))),(
                            c':C ring)) (
                      (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                      (adic_completion_field_hom (ring_of_integers
                             (k:A ring),ring_of_integers (l':D ring))
                       ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
          (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))),(
                       c':C ring)) (
                 (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                 (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l':D ring))
                  ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
          (unit_group (c':C ring),\n x. group_zpow (unit_group c') x n)
          (\f x. (f:C->C) x) 2 (rho1:(C->C)->B->B) (
                (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                (adic_completion_field_hom (ring_of_integers
                       (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
                 (W:B->bool) (W':D->bool)))
          (u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool)) =
    (group_continuous_compatible_cohomology_map (galois_group((
                       fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) (P:A->bool))),(
                       c':C ring)) (
                 (ph':((num->D->bool)#(num->D->bool)->bool)->C) o
                 (adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l':D ring))
                  ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
     (krull_topology((fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))),(c':C
                  ring)) ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
            (adic_completion_field_hom
             (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
             ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
     (unit_group (c':C ring),\n x. group_zpow (unit_group c') x n)
     (\f x. (f:C->C) x) 2 (rho2:(C->C)->D->D)
     (ph':((num->D->bool)#(num->D->bool)->bool)->C) (
           group_continuous_compatible_cohomology_map (
                 decomposition_group(k:A ring,l':D ring)
                 ((j:B->D) o (h:A->B)) (W':D->bool)) (discrete_topology(
                       group_carrier (
                             decomposition_group(k:A ring,l':D ring)
                             ((j:B->D) o (h:A->B)) (W':D->bool))))
           (unit_group (fraction_ring(adic_completion_ring
                        (ring_of_integers (l':D ring)) (W':D->bool))),\n
            x. group_zpow (unit_group (fraction_ring(adic_completion_ring
                              (ring_of_integers (l':D ring)) (W':D->bool))))
            x n) (\f y. adic_completion_field_hom
                 (ring_of_integers (l':D ring),ring_of_integers l') f
                 (W':D->bool) W' y) 2 (r:(D->D)->B->B) (
                 adic_completion_field_hom (ring_of_integers
                       (l:B ring),ring_of_integers (l':D ring)) (j:B->D)
                 (W:B->bool) (W':D->bool))
           (u:((num->B->B)->(num->B->bool)#(num->B->bool)->bool)->bool)))`
    (LABEL_TAC "fun1") THENL
   [USE_THEN "eqz" (SUBST1_TAC o SYM) THEN USE_THEN "cmpz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier (
                decomposition_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B)) (W':D->bool))) /\ ~(CARD(
                group_carrier (decomposition_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B)) (W':D->bool))) = 0)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`]
          NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `group_carrier (decomposition_group(k:A ring,l':D ring)
            ((j:B->D) o (h:A->B)) (W':D->bool)) subgroup_of
      galois_group(k,l') ((j:B->D) o (h:A->B))` ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier (
                  decomposition_group(k:A ring,l':D ring)
                  ((j:B->D) o (h:A->B)) (W':D->bool)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
            FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id (decomposition_group(k:A ring,l':D ring)
            ((j:B->D) o (h:A->B)) (W':D->bool))` THEN
      REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `local_brauer_class ((fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) (P:A->bool))),(c':C ring))
    (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
    (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) (CARD(group_carrier
    (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))) = group_pow
    (FST(group_continuous_cohomology
    (galois_group((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),(c':C ring))
    ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool))))
    (krull_topology((fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))),c') ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))) (unit_group
    c',\n x. group_zpow (unit_group c') x n) (\f x. (f:C->C) x) 2))
    (local_brauer_class ((fraction_ring(adic_completion_ring (ring_of_integers
    (k:A ring)) (P:A->bool))),c')
    ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
    (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
    (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))
    (CARD(group_carrier (decomposition_group(k:A ring,l':D ring) ((j:B->D) o
    (h:A->B)) (W':D->bool))))) (CARD(group_carrier (decomposition_group(l:B
    ring,l':D ring) (j:B->D) (W':D->bool))))` (LABEL_TAC "pow") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`; `P:A->bool`;
     `W':D->bool`; `c':C ring`;
     `(ph':((num->D->bool)#(num->D->bool)->bool)->C)`] LOCU_SETUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    SUBGOAL_THEN `IMAGE (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
      (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) (ring_carrier
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool)))) = IMAGE ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))
      (ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (P:A->bool))))` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!(f:X->Y) g s. (!x. x IN s ==> f x = g x) ==>
       IMAGE f s = IMAGE g s`) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_closure ((fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (P:A->bool))),(c':C ring))
      (((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
      (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool))) /\ algebraic_closure
      ((fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool))),(c':C ring))
      ((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`
      STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_closure]; ALL_TAC] THEN
    SUBGOAL_THEN `CARD(group_carrier (decomposition_group(k:A ring,l':D ring)
      ((j:B->D) o (h:A->B)) (W':D->bool))) = CARD(group_carrier
      (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))) *
      CARD(group_carrier (decomposition_group(l:B ring,l':D ring) (j:B->D)
      (W':D->bool))) /\ 0 < CARD(group_carrier (decomposition_group(k:A
      ring,l:B ring) (h:A->B) (W:B->bool))) /\ 0 < CARD(group_carrier
      (decomposition_group(l:B ring,l':D ring) (j:B->D) (W':D->bool)))`
      STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(prove
       (`!e n n':num. e * n = n' /\ ~(n = 0) /\ ~(n' = 0) ==> n' = n * e /\ 0 <
         n /\ 0 < e`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)
          THEN
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; LT_NZ] THEN MESON_TAC[MULT_SYM]))
          THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT] o check (fun
        th ->
        can (term_match [] `(a:num) divides b`) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (P:A->bool)))`; `c':C ring`;
      `(((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
      (l':D ring)) (j:B->D) (W:B->bool) (W':D->bool))) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)))`; `CARD(group_carrier
      (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool)))`]
      LOCAL_BRAUER_CLASS_EQ_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (P:A->bool)))`; `c':C ring`;
      `((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`;
      `CARD(group_carrier (decomposition_group(k:A ring,l:B ring) (h:A->B)
      (W:B->bool)))`] LOCAL_BRAUER_CLASS_EQ_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (P:A->bool)))`; `c':C ring`;
      `((ph':((num->D->bool)#(num->D->bool)->bool)->C) o
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
      (l':D ring)) ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)))`;
      `CARD(group_carrier (decomposition_group(k:A ring,l:B ring) (h:A->B)
      (W:B->bool)))`; `CARD(group_carrier (decomposition_group(l:B ring,l':D
      ring) (j:B->D) (W':D->bool)))`] LOCAL_BRAUER_CLASS_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[brauer_group; zmodule] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "infc" SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
               `P:A->bool`; `W':D->bool`; `c':C ring`;
               `ph':((num->D->bool)#(num->D->bool)->bool)->C`]
         LOCAL_GALOIS_DECOMPOSITION_COHOMOLOGY_2_INFLATION) THEN ANTS_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[ASSUME `(\g. @f. f IN
                      group_carrier (
                            decomposition_group(k:A ring,l':D ring)
                            ((j:B->D) o (h:A->B)) (W':D->bool)) /\ !y. y
                      IN ring_carrier (fraction_ring(adic_completion_ring
                                  (ring_of_integers (l':D ring))
                                  (W':D->bool))) ==> (
                            ph':((num->D->bool)#(num->D->bool)->bool)->C)(
                            adic_completion_field_hom (ring_of_integers
                                  (l':D ring),ring_of_integers (l':D ring))
                            f (W':D->bool) (W':D->bool) y) =
                      g((ph':((num->D->bool)#(num->D->bool)->bool)->C) y))
                = (rho2:(C->C)->D->D)`] o CONJUNCT2 o CONJUNCT2) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(
                      decomposition_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B)) (W':D->bool))`; `(unit_group
                      (fraction_ring(adic_completion_ring
                             (ring_of_integers (l':D ring)) (W':D->bool)))
                        ,\n x. group_zpow (unit_group (fraction_ring(
                                        adic_completion_ring
                                        (ring_of_integers (l':D ring))
                                        (W':D->bool)))) x n)`; `(\f y.
                      adic_completion_field_hom
                      (ring_of_integers (l':D ring),ring_of_integers l') f
                      (W':D->bool) W' y)`; `2:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY) THEN
    ANTS_TAC THENL
     [USE_THEN "discd2" (ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
            [discrete_group_module]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`integer_ring`; `(
                       decomposition_group(k:A ring,l:B ring) (h:A->B)
                       (W:B->bool))`; `(discrete_topology(group_carrier
                             (decomposition_group(k:A ring,l:B ring)
                              (h:A->B) (W:B->bool))))`; `(
                       decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool))`; `(
                       discrete_topology(group_carrier (
                                   decomposition_group(k:A ring,l':D ring)
                                   ((j:B->D) o (h:A->B)) (W':D->bool))))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool)))
                     ,\n x. group_zpow (unit_group (fraction_ring(
                                     adic_completion_ring
                                     (ring_of_integers (l:B ring))
                                     (W:B->bool)))) x n)`; `(\f y.
                       adic_completion_field_hom
                       (ring_of_integers (l:B ring),ring_of_integers l) f
                       (W:B->bool) W y)`; `(unit_group (fraction_ring(
                                   adic_completion_ring
                                   (ring_of_integers (l':D ring))
                                   (W':D->bool))),\n x. group_zpow
                       (unit_group (fraction_ring(adic_completion_ring
                                    (ring_of_integers (l':D ring))
                                    (W':D->bool)))) x n)`;
                   `(\f y. adic_completion_field_hom
                     (ring_of_integers (l':D ring),ring_of_integers l') f
                     (W':D->bool) W' y)`; `(r:(D->D)->B->B)`; `(
                           adic_completion_field_hom (ring_of_integers
                                 (l:B ring),ring_of_integers (l':D ring))
                           (j:B->D) (W:B->bool) (W':D->bool))`; `2:num`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
            CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fun1" (SUBST1_TAC o SYM) THEN USE_THEN "e1" SUBST1_TAC THEN
      USE_THEN "pow" SUBST1_TAC THEN
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
                 `P:A->bool`; `W':D->bool`; `c':C ring`;
                 `ph':((num->D->bool)#(num->D->bool)->bool)->C`]
           LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(\g. @f. f IN group_carrier (
                        decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool)) /\ !y. y IN
                  ring_carrier (fraction_ring(adic_completion_ring
                              (ring_of_integers (l':D ring)) (W':D->bool)))
                  ==> (ph':((num->D->bool)#(num->D->bool)->bool)->C)(
                        adic_completion_field_hom (ring_of_integers
                              (l':D ring),ring_of_integers (l':D ring)) f
                        (W':D->bool) (W':D->bool) y) =
                  g((ph':((num->D->bool)#(num->D->bool)->bool)->C) y)) =
            (rho2:(C->C)->D->D)`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o MATCH_MP
            MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[FST] THEN
      DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
      FIRST_ASSUM ACCEPT_TAC]));;

the_interface := localfield_fundamental_saved_interface;;
