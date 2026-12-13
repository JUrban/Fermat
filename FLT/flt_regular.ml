(* ========================================================================= *)
(* Fermat's Last Theorem for regular primes (Kummer): FLT for every odd      *)
(* prime p prime to the class number of Q(z), z of order p (FLT_REGULAR),    *)
(* and so for 5, 7, 11 and 13 (FLT_5, FLT_7, FLT_11, FLT_13), whose          *)
(* cyclotomic integers form a principal ideal domain. No new constant.       *)
(*                                                                           *)
(* Routes. FLT_REGULAR is CYCLOTOMIC_FIELD_FLT_KUMMER of                     *)
(* FLT/flt_regular_case_ii.ml (Cases I and II, with Kummer's lemma as a      *)
(* hypothesis) with CYCLOTOMIC_FIELD_KUMMER_LEMMA of                         *)
(* FLT/kummer_lemma.ml.                                                      *)
(* Its hypothesis asks for some model (k,z) of Q(zeta_p) in ANT's            *)
(* conventions; CYCLOTOMIC_FIELD_EXISTS gives one for every n <> 0, at the   *)
(* type of Kronecker's construction over the rationals of real_ring. With    *)
(* class number one (NUMBER_FIELD_PID_EQ_CLASS_NUMBER_1) this gives FLT      *)
(* whenever Z[z] is a principal ideal domain (FLT_CYCLOTOMIC_PID), and       *)
(* CYCLOTOMIC_FIELD_PID_5 to CYCLOTOMIC_FIELD_PID_13 of                      *)
(* FLT/cyclotomic_class.ml give FLT_5 to FLT_13.                             *)
(*                                                                           *)
(* Uses: FLT/kummer_lemma.ml (and through it                                 *)
(* FLT/flt_regular_case_ii.ml), FLT/cyclotomic_class.ml,                     *)
(* ANT/cyclotomic_field.ml (Kronecker's construction and the                 *)
(* irreducibility of cyclotomic polynomials) and ANT/classgroup.ml.          *)
(*                                                                           *)
(* FLT_5 to FLT_13 (for integers) give MAZUR_FREY_SMALL.                     *)
(* ========================================================================= *)

needs "ANT/cyclotomic_field.ml";;
needs "ANT/classgroup.ml";;
needs "FLT/cyclotomic_class.ml";;
needs "FLT/kummer_lemma.ml";;

(* ------------------------------------------------------------------------- *)
(* FLT for regular primes.                                                   *)
(* ------------------------------------------------------------------------- *)

(* FLT for a regular odd prime: Kummer's lemma discharges the hypothesis of  *)
(* CYCLOTOMIC_FIELD_FLT_KUMMER.                                              *)
let FLT_REGULAR = prove
 (`!p. prime p /\ ~(p = 2) /\
      (?(k:A ring) z. number_field k /\ z IN ring_carrier k /\
                      ring_order k z = p /\ subfield_generated k {z} = k /\
                      coprime(p,class_number(ring_of_integers k)))
      ==> !x y w:int. x pow p + y pow p = w pow p
                      ==> x = &0 \/ y = &0 \/ w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CYCLOTOMIC_FIELD_FLT_KUMMER THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CYCLOTOMIC_FIELD_KUMMER_LEMMA THEN EXISTS_TAC `z:A` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FLT for 5, 7, 11 and 13.                                                  *)
(* ------------------------------------------------------------------------- *)

(* FLT for an odd prime p when the ring of integers of Q(zeta_p) is a        *)
(* principal ideal domain, i.e. has class number 1: FLT_REGULAR for the      *)
(* model of CYCLOTOMIC_FIELD_EXISTS.                                         *)
let FLT_CYCLOTOMIC_PID = prove
 (`!p. prime p /\ ~(p = 2) /\
       (!(k:(((1->num)->real)->bool) ring) z.
           number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
           subfield_generated k {z} = k
           ==> PID(ring_of_integers k))
       ==> !x y w:int. x pow p + y pow p = w pow p
                       ==> x = &0 \/ y = &0 \/ w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:((1->num)->real)->bool`,`:A`] FLT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` CYCLOTOMIC_FIELD_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `class_number(ring_of_integers(k:(((1->num)->real)->bool) ring)) = 1`
   (fun th -> REWRITE_TAC[th; COPRIME_1]) THEN
  MP_TAC(ISPEC `k:(((1->num)->real)->bool) ring`
    NUMBER_FIELD_PID_EQ_CLASS_NUMBER_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `z:((1->num)->real)->bool` THEN ASM_REWRITE_TAC[]);;

(* FLT for exponent 5.                                                       *)
let FLT_5 = prove
 (`!x y z:int. x pow 5 + y pow 5 = z pow 5 ==> x = &0 \/ y = &0 \/ z = &0`,
  MATCH_MP_TAC FLT_CYCLOTOMIC_PID THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV; CONV_TAC NUM_REDUCE_CONV;
    MATCH_ACCEPT_TAC CYCLOTOMIC_FIELD_PID_5]);;

(* FLT for exponent 7.                                                       *)
let FLT_7 = prove
 (`!x y z:int. x pow 7 + y pow 7 = z pow 7 ==> x = &0 \/ y = &0 \/ z = &0`,
  MATCH_MP_TAC FLT_CYCLOTOMIC_PID THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV; CONV_TAC NUM_REDUCE_CONV;
    MATCH_ACCEPT_TAC CYCLOTOMIC_FIELD_PID_7]);;

(* FLT for exponent 11.                                                      *)
let FLT_11 = prove
 (`!x y z:int. x pow 11 + y pow 11 = z pow 11
               ==> x = &0 \/ y = &0 \/ z = &0`,
  MATCH_MP_TAC FLT_CYCLOTOMIC_PID THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV; CONV_TAC NUM_REDUCE_CONV;
    MATCH_ACCEPT_TAC CYCLOTOMIC_FIELD_PID_11]);;

(* FLT for exponent 13.                                                      *)
let FLT_13 = prove
 (`!x y z:int. x pow 13 + y pow 13 = z pow 13
               ==> x = &0 \/ y = &0 \/ z = &0`,
  MATCH_MP_TAC FLT_CYCLOTOMIC_PID THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV; CONV_TAC NUM_REDUCE_CONV;
    MATCH_ACCEPT_TAC CYCLOTOMIC_FIELD_PID_13]);;
