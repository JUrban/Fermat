(* ========================================================================= *)
(* The local-global map on torsion points.                                   *)
(*                                                                           *)
(*   an embedding e of Qbar into an algebraic closure c of Q_p satisfies     *)
(*   e o L2G(t) = t o e (local_galois_to_global), so ec_map e                *)
(*   intertwines the two Galois actions on points                            *)
(*   (EC_MAP_LOCAL_GALOIS_TO_GLOBAL); it maps E(Qbar)[n] injectively and     *)
(*   additively into E(c)[n] (EC_TORSION_LOCAL_GALOIS_TO_GLOBAL)             *)
(*                                                                           *)
(* FLT/localfield_l2g.ml is loaded with type_invention_error off; the        *)
(* flag is restored afterwards.                                              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalfrob.ml";;
let eclocalglobal_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localfield_l2g.ml";;
type_invention_error := eclocalglobal_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eclocalglobal_iface = !the_interface;;
let ellport_eclocalglobal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The local-global map on points and on torsion.                            *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_LOCAL_GALOIS_TO_GLOBAL = prove
 (`!(k:A ring) (c:C ring) e t a1 a2 a3 a4 a6 P.
        galois_extension(subfield_generated k {},k) I /\ field c /\
        ring_monomorphism(k,c) e /\ ring_automorphism c t /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> ec_map e (ec_map (local_galois_to_global (k,c) e t) P) =
            ec_map t (ec_map e P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) P` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve] THEN
  ASM_SIMP_TAC[]);;

let EC_TORSION_LOCAL_GALOIS_TO_GLOBAL = prove
 (`!p (c:C ring) h (k:A ring) e A1 A2 A3 A4 A6 n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(k,c) e /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)
        ==> ?psi. (!P. P IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) n
                       ==> psi P IN
                           ec_tors(c,ring_of_int c A1,ring_of_int c A2,
                                   ring_of_int c A3,ring_of_int c A4,
                                   ring_of_int c A6) n) /\
                  (!P Q. P IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) n /\
                         Q IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) n
                         ==> psi(ec_add(k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) P Q) =
                             ec_add(c,ring_of_int c A1,ring_of_int c A2,
                                    ring_of_int c A3,ring_of_int c A4,
                                    ring_of_int c A6) (psi P) (psi Q)) /\
                  (!P Q. P IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) n /\
                         Q IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) n /\
                         psi P = psi Q
                         ==> P = Q) /\
                  (!t P. t IN group_carrier
                               (galois_group(padic_number_field p,c) h) /\
                         P IN ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) n
                         ==> psi(ec_map (local_galois_to_global (k,c) e t) P) =
                             ec_map t (psi P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `ec_map (e:A->C)` THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `!m. (e:A->C)(ring_of_int k m) = ring_of_int c m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`] EC_TORSION_MAP) THEN
  ASM_REWRITE_TAC[RING_OF_INT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "inj")) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "map" MATCH_ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`;
                   `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                   `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                   `ring_of_int (k:A ring) A6`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_ADD_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `P:(A#A)option`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`;
                   `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                   `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                   `ring_of_int (k:A ring) A6`; `P:(A#A)option`]
      EC_MAP_LOCAL_GALOIS_TO_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM)]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eclocalglobal_iface;;
type_invention_error := ellport_eclocalglobal_tie;;
