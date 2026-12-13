(* ========================================================================= *)
(* Torsion prime to the residue characteristic is integral at any valuation  *)
(* subring of any field.                                                     *)
(*                                                                           *)
(*   the group law near O at a valuation subring v of a field, for an        *)
(*   integral model: points with x outside v and NONE form a subgroup, and   *)
(*   with t = x / y the sum is t1 + t2 up to c^2 v when t1 / c and t2 / c    *)
(*   lie in v (EC_VALUATION_FORMAL_ADD)                                      *)
(*   an odd n that is a unit of v kills no point with x outside v            *)
(*   (EC_TORSION_VALUATION_INTEGRAL)                                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/echeighttwo.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectorsval_iface = !the_interface;;
let ellport_ectorsval_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The group law near O at a valuation subring.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The algebra in the (t,s) plane over any ring: the chord through two       *)
(* points, the third root and the Vieta relations in t and in x.             *)
(* ------------------------------------------------------------------------- *)

let TVA_CHORD = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t1 s1 t2 s2.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t1 IN ring_carrier r /\
        s1 IN ring_carrier r /\ t2 IN ring_carrier r /\ s2 IN ring_carrier r /\
        ring_add r s1
          (ring_add r (ring_mul r a1 (ring_mul r t1 s1))
             (ring_mul r a3 (ring_pow r s1 2))) =
        ring_add r (ring_pow r t1 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t1 2) s1))
             (ring_add r (ring_mul r a4 (ring_mul r t1 (ring_pow r s1 2)))
                (ring_mul r a6 (ring_pow r s1 3)))) /\
        ring_add r s2
          (ring_add r (ring_mul r a1 (ring_mul r t2 s2))
             (ring_mul r a3 (ring_pow r s2 2))) =
        ring_add r (ring_pow r t2 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t2 2) s2))
             (ring_add r (ring_mul r a4 (ring_mul r t2 (ring_pow r s2 2)))
                (ring_mul r a6 (ring_pow r s2 3))))
        ==> ring_mul r (ring_sub r s2 s1)
              (ring_add r (ring_1 r)
                 (ring_sub r
                    (ring_add r (ring_mul r a1 t2)
                       (ring_mul r a3 (ring_add r s1 s2)))
                    (ring_add r (ring_mul r a2 (ring_pow r t2 2))
                       (ring_add r
                          (ring_mul r a4 (ring_mul r t2 (ring_add r s1 s2)))
                          (ring_mul r a6
                             (ring_add r (ring_pow r s1 2)
                                (ring_add r (ring_mul r s1 s2)
                                   (ring_pow r s2 2)))))))) =
            ring_mul r (ring_sub r t2 t1)
              (ring_add r
                 (ring_add r (ring_pow r t1 2)
                    (ring_add r (ring_mul r t1 t2) (ring_pow r t2 2)))
                 (ring_sub r
                    (ring_add r
                       (ring_mul r a2 (ring_mul r s1 (ring_add r t1 t2)))
                       (ring_mul r a4 (ring_pow r s1 2)))
                    (ring_mul r a1 s1)))`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca1"; "ca2"; "ca3"; "ca4"; "ca6"; "ct1"; "cs1"; "ct2"; "cs2";
                  "h1"; "h2"] THEN
  LSM_COMBO_TAC `r:A ring`
   [`ring_1 r:A`,"h2";
    `ring_neg r (ring_1 r):A`,"h1"]);;

let TVA_CUBIC = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t1 t2 t3 s1 s2 s3 l n d.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t1 IN ring_carrier r /\
        t2 IN ring_carrier r /\ t3 IN ring_carrier r /\ l IN ring_carrier r /\
        n IN ring_carrier r /\ d IN ring_carrier r /\
        s1 = ring_add r (ring_mul r l t1) n /\
        s2 = ring_add r (ring_mul r l t2) n /\
        s3 = ring_add r (ring_mul r l t3) n /\
        ring_add r s1
          (ring_add r (ring_mul r a1 (ring_mul r t1 s1))
             (ring_mul r a3 (ring_pow r s1 2))) =
        ring_add r (ring_pow r t1 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t1 2) s1))
             (ring_add r (ring_mul r a4 (ring_mul r t1 (ring_pow r s1 2)))
                (ring_mul r a6 (ring_pow r s1 3)))) /\
        ring_mul r l
          (ring_add r (ring_1 r)
             (ring_sub r
                (ring_add r (ring_mul r a1 t2)
                   (ring_mul r a3 (ring_add r s1 s2)))
                (ring_add r (ring_mul r a2 (ring_pow r t2 2))
                   (ring_add r
                      (ring_mul r a4 (ring_mul r t2 (ring_add r s1 s2)))
                      (ring_mul r a6
                         (ring_add r (ring_pow r s1 2)
                            (ring_add r (ring_mul r s1 s2)
                               (ring_pow r s2 2)))))))) =
        ring_add r
          (ring_add r (ring_pow r t1 2)
             (ring_add r (ring_mul r t1 t2) (ring_pow r t2 2)))
          (ring_sub r
             (ring_add r (ring_mul r a2 (ring_mul r s1 (ring_add r t1 t2)))
                (ring_mul r a4 (ring_pow r s1 2)))
             (ring_mul r a1 s1)) /\
        d =
        ring_add r (ring_1 r)
          (ring_add r (ring_mul r a2 l)
             (ring_add r (ring_mul r a4 (ring_pow r l 2))
                (ring_mul r a6 (ring_pow r l 3)))) /\
        ring_mul r d (ring_add r t1 (ring_add r t2 t3)) =
        ring_sub r
          (ring_add r (ring_mul r a1 l) (ring_mul r a3 (ring_pow r l 2)))
          (ring_add r (ring_mul r a2 n)
             (ring_add r
                (ring_mul r (ring_of_num r 2) (ring_mul r a4 (ring_mul r l n)))
                (ring_mul r (ring_of_num r 3)
                   (ring_mul r a6 (ring_mul r (ring_pow r l 2) n)))))
        ==> ring_add r s3
              (ring_add r (ring_mul r a1 (ring_mul r t3 s3))
                 (ring_mul r a3 (ring_pow r s3 2))) =
            ring_add r (ring_pow r t3 3)
              (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t3 2) s3))
                 (ring_add r (ring_mul r a4 (ring_mul r t3 (ring_pow r s3 2)))
                    (ring_mul r a6 (ring_pow r s3 3)))) /\
            ring_mul r d
              (ring_add r (ring_mul r t1 t2)
                 (ring_add r (ring_mul r t1 t3) (ring_mul r t2 t3))) =
            ring_neg r
              (ring_sub r
                 (ring_add r l
                    (ring_add r (ring_mul r a1 n)
                       (ring_mul r (ring_of_num r 2)
                          (ring_mul r a3 (ring_mul r l n)))))
                 (ring_add r (ring_mul r a4 (ring_pow r n 2))
                    (ring_mul r (ring_of_num r 3)
                       (ring_mul r a6 (ring_mul r l (ring_pow r n 2)))))) /\
            ring_mul r d (ring_mul r t1 (ring_mul r t2 t3)) =
            ring_sub r (ring_add r n (ring_mul r a3 (ring_pow r n 2)))
              (ring_mul r a6 (ring_pow r n 3))`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca1"; "ca2"; "ca3"; "ca4"; "ca6"; "ct1"; "ct2"; "ct3"; "cl";
                  "cn"; "cd"; "s1"; "s2"; "s3"; "h1"; "hl"; "hA"; "hE"] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST_ALL_TAC) ["s1"; "s2"; "s3"] THEN
  REPEAT CONJ_TAC THENL
   [LSM_COMBO_TAC `r:A ring`
     [`ring_1 r:A`,"h1";
      `ring_sub r t3 t1:A`,"hl";
      `ring_neg r (ring_mul r (ring_sub r t3 t1) (ring_sub r t3 t2)):A`,"hE";
      `ring_mul r (ring_sub r t3 t1)
         (ring_mul r (ring_sub r t3 t2)
            (ring_add r t1 (ring_add r t2 t3))):A`,"hA"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_1 r:A`,"hl";
      `ring_add r t1 t2:A`,"hE";
      `ring_sub r
         (ring_add r (ring_mul r t1 t2)
            (ring_add r (ring_mul r t1 t3) (ring_mul r t2 t3)))
         (ring_mul r (ring_add r t1 t2)
            (ring_add r t1 (ring_add r t2 t3))):A`,"hA"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_neg r (ring_1 r):A`,"h1";
      `t1:A`,"hl";
      `ring_mul r t1 t2:A`,"hE";
      `ring_sub r (ring_mul r t1 (ring_mul r t2 t3))
         (ring_mul r (ring_mul r t1 t2)
            (ring_add r t1 (ring_add r t2 t3))):A`,"hA"]]);;

let TVA_SYM = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t1 t2 t3 s1 s2 s3 l n d.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t1 IN ring_carrier r /\
        t2 IN ring_carrier r /\ t3 IN ring_carrier r /\ l IN ring_carrier r /\
        n IN ring_carrier r /\ d IN ring_carrier r /\
        s1 = ring_add r (ring_mul r l t1) n /\
        s2 = ring_add r (ring_mul r l t2) n /\
        s3 = ring_add r (ring_mul r l t3) n /\
        d =
        ring_add r (ring_1 r)
          (ring_add r (ring_mul r a2 l)
             (ring_add r (ring_mul r a4 (ring_pow r l 2))
                (ring_mul r a6 (ring_pow r l 3)))) /\
        ring_mul r d (ring_add r t1 (ring_add r t2 t3)) =
        ring_sub r
          (ring_add r (ring_mul r a1 l) (ring_mul r a3 (ring_pow r l 2)))
          (ring_add r (ring_mul r a2 n)
             (ring_add r
                (ring_mul r (ring_of_num r 2) (ring_mul r a4 (ring_mul r l n)))
                (ring_mul r (ring_of_num r 3)
                   (ring_mul r a6 (ring_mul r (ring_pow r l 2) n))))) /\
        ring_mul r d
          (ring_add r (ring_mul r t1 t2)
             (ring_add r (ring_mul r t1 t3) (ring_mul r t2 t3))) =
        ring_neg r
          (ring_sub r
             (ring_add r l
                (ring_add r (ring_mul r a1 n)
                   (ring_mul r (ring_of_num r 2)
                      (ring_mul r a3 (ring_mul r l n)))))
             (ring_add r (ring_mul r a4 (ring_pow r n 2))
                (ring_mul r (ring_of_num r 3)
                   (ring_mul r a6 (ring_mul r l (ring_pow r n 2)))))) /\
        ring_mul r d (ring_mul r t1 (ring_mul r t2 t3)) =
        ring_sub r (ring_add r n (ring_mul r a3 (ring_pow r n 2)))
          (ring_mul r a6 (ring_pow r n 3))
        ==> ring_mul r d (ring_mul r s1 (ring_mul r s2 s3)) = ring_pow r n 3 /\
            ring_mul r d
              (ring_add r (ring_mul r t1 (ring_mul r s2 s3))
                 (ring_add r (ring_mul r t2 (ring_mul r s1 s3))
                    (ring_mul r t3 (ring_mul r s1 s2)))) =
            ring_sub r (ring_mul r n (ring_pow r l 2))
              (ring_add r (ring_mul r a1 (ring_mul r l (ring_pow r n 2)))
                 (ring_mul r a2 (ring_pow r n 3))) /\
            ring_mul r d
              (ring_add r (ring_mul r t1 (ring_mul r t2 s3))
                 (ring_add r (ring_mul r t1 (ring_mul r t3 s2))
                    (ring_mul r t2 (ring_mul r t3 s1)))) =
            ring_add r
              (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r l n))
                 (ring_mul r a3 (ring_mul r l (ring_pow r n 2))))
              (ring_sub r (ring_mul r a4 (ring_pow r n 3))
                 (ring_mul r a1 (ring_pow r n 2)))`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca1"; "ca2"; "ca3"; "ca4"; "ca6"; "ct1"; "ct2"; "ct3"; "cl";
                  "cn"; "cd"; "s1"; "s2"; "s3"; "hA"; "hE"; "h2"; "h3"] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST_ALL_TAC) ["s1"; "s2"; "s3"] THEN
  REPEAT CONJ_TAC THENL
   [LSM_COMBO_TAC `r:A ring`
     [`ring_pow r l 3:A`,"h3";
      `ring_mul r (ring_pow r l 2) n:A`,"h2";
      `ring_mul r l (ring_pow r n 2):A`,"hE";
      `ring_pow r n 3:A`,"hA"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_mul r (ring_of_num r 3) (ring_pow r l 2):A`,"h3";
      `ring_mul r (ring_of_num r 2) (ring_mul r l n):A`,"h2";
      `ring_pow r n 2:A`,"hE"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_mul r (ring_of_num r 3) l:A`,"h3";
      `n:A`,"h2"]]);;

let TVA_VIETA_INV = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t1 t2 t3 s1 s2 s3 l n d i1 i2 i3 ni.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t1 IN ring_carrier r /\
        t2 IN ring_carrier r /\ t3 IN ring_carrier r /\ s1 IN ring_carrier r /\
        s2 IN ring_carrier r /\ s3 IN ring_carrier r /\ l IN ring_carrier r /\
        n IN ring_carrier r /\ d IN ring_carrier r /\ i1 IN ring_carrier r /\
        i2 IN ring_carrier r /\ i3 IN ring_carrier r /\ ni IN ring_carrier r /\
        ring_mul r s1 i1 = ring_1 r /\
        ring_mul r s2 i2 = ring_1 r /\
        ring_mul r s3 i3 = ring_1 r /\
        ring_mul r n ni = ring_1 r /\
        s1 = ring_add r (ring_mul r l t1) n /\
        s2 = ring_add r (ring_mul r l t2) n /\
        s3 = ring_add r (ring_mul r l t3) n /\
        ring_mul r d (ring_mul r s1 (ring_mul r s2 s3)) = ring_pow r n 3 /\
        ring_mul r d
          (ring_add r (ring_mul r t1 (ring_mul r s2 s3))
             (ring_add r (ring_mul r t2 (ring_mul r s1 s3))
                (ring_mul r t3 (ring_mul r s1 s2)))) =
        ring_sub r (ring_mul r n (ring_pow r l 2))
          (ring_add r (ring_mul r a1 (ring_mul r l (ring_pow r n 2)))
             (ring_mul r a2 (ring_pow r n 3))) /\
        ring_mul r d
          (ring_add r (ring_mul r t1 (ring_mul r t2 s3))
             (ring_add r (ring_mul r t1 (ring_mul r t3 s2))
                (ring_mul r t2 (ring_mul r t3 s1)))) =
        ring_add r
          (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r l n))
             (ring_mul r a3 (ring_mul r l (ring_pow r n 2))))
          (ring_sub r (ring_mul r a4 (ring_pow r n 3))
             (ring_mul r a1 (ring_pow r n 2))) /\
        ring_mul r d (ring_mul r t1 (ring_mul r t2 t3)) =
        ring_sub r (ring_add r n (ring_mul r a3 (ring_pow r n 2)))
          (ring_mul r a6 (ring_pow r n 3))
        ==> i1 =
            ring_add r
              (ring_mul r (ring_mul r (ring_neg r l) ni) (ring_mul r t1 i1))
              ni /\
            i2 =
            ring_add r
              (ring_mul r (ring_mul r (ring_neg r l) ni) (ring_mul r t2 i2))
              ni /\
            i3 =
            ring_add r
              (ring_mul r (ring_mul r (ring_neg r l) ni) (ring_mul r t3 i3))
              ni /\
            ring_add r (ring_mul r t1 i1)
              (ring_add r (ring_mul r t2 i2) (ring_mul r t3 i3)) =
            ring_sub r
              (ring_add r (ring_pow r (ring_mul r (ring_neg r l) ni) 2)
                 (ring_mul r a1 (ring_mul r (ring_neg r l) ni)))
              a2 /\
            ring_add r (ring_mul r (ring_mul r t1 i1) (ring_mul r t2 i2))
              (ring_add r (ring_mul r (ring_mul r t1 i1) (ring_mul r t3 i3))
                 (ring_mul r (ring_mul r t2 i2) (ring_mul r t3 i3))) =
            ring_sub r a4
              (ring_add r
                 (ring_mul r (ring_of_num r 2)
                    (ring_mul r (ring_mul r (ring_neg r l) ni) ni))
                 (ring_add r (ring_mul r a1 ni)
                    (ring_mul r a3 (ring_mul r (ring_neg r l) ni)))) /\
            ring_mul r (ring_mul r t1 i1)
              (ring_mul r (ring_mul r t2 i2) (ring_mul r t3 i3)) =
            ring_sub r (ring_add r (ring_pow r ni 2) (ring_mul r a3 ni)) a6`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["ca1"; "ca2"; "ca3"; "ca4"; "ca6"; "ct1"; "ct2"; "ct3"; "cs1";
                  "cs2"; "cs3"; "cl"; "cn"; "cd"; "ci1"; "ci2"; "ci3"; "cni";
                  "j1"; "j2"; "j3"; "jn"; "e1"; "e2"; "e3"; "p0"; "p1"; "p2";
                  "p3"] THEN
  SUBGOAL_THEN
   `ring_mul r i1 (ring_mul r i2 i3) = ring_mul r d (ring_pow r ni 3):A`
  (LABEL_TAC "ei") THENL
   [LSM_COMBO_TAC `r:A ring`
     [`ring_neg r
         (ring_mul r (ring_mul r i1 (ring_mul r i2 i3))
            (ring_add r (ring_1 r)
               (ring_add r (ring_mul r n ni)
                  (ring_mul r (ring_pow r n 2) (ring_pow r ni 2))))):A`,"jn";
      `ring_neg r
         (ring_mul r (ring_pow r ni 3)
            (ring_mul r i1 (ring_mul r i2 i3))):A`,"p0";
      `ring_mul r d (ring_pow r ni 3):A`,"j1";
      `ring_mul r (ring_mul r d (ring_pow r ni 3)) (ring_mul r s1 i1):A`,"j2";
      `ring_mul r (ring_mul r d (ring_pow r ni 3))
         (ring_mul r (ring_mul r s1 i1) (ring_mul r s2 i2)):A`,"j3"];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [LSM_COMBO_TAC `r:A ring`
     [`ni:A`,"j1";
      `ring_neg r i1:A`,"jn";
      `ring_neg r (ring_mul r ni i1):A`,"e1"];
    LSM_COMBO_TAC `r:A ring`
     [`ni:A`,"j2";
      `ring_neg r i2:A`,"jn";
      `ring_neg r (ring_mul r ni i2):A`,"e2"];
    LSM_COMBO_TAC `r:A ring`
     [`ni:A`,"j3";
      `ring_neg r i3:A`,"jn";
      `ring_neg r (ring_mul r ni i3):A`,"e3"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_add r (ring_mul r t1 (ring_mul r s2 s3))
         (ring_add r (ring_mul r t2 (ring_mul r s1 s3))
            (ring_mul r t3 (ring_mul r s1 s2))):A`,"ei";
      `ring_pow r ni 3:A`,"p1";
      `ring_sub r
         (ring_sub r (ring_mul r (ring_pow r l 2) (ring_pow r ni 2))
            (ring_mul r (ring_mul r a1 (ring_mul r l ni))
               (ring_add r (ring_1 r) (ring_mul r n ni))))
         (ring_mul r a2
            (ring_add r (ring_1 r)
               (ring_add r (ring_mul r n ni)
                  (ring_mul r (ring_pow r n 2) (ring_pow r ni 2))))):A`,"jn";
      `ring_neg r
         (ring_add r (ring_mul r (ring_mul r t2 i2) (ring_mul r s3 i3))
            (ring_mul r (ring_mul r t3 i3) (ring_mul r s2 i2))):A`,"j1";
      `ring_neg r
         (ring_add r (ring_mul r (ring_mul r t1 i1) (ring_mul r s3 i3))
            (ring_mul r t3 i3)):A`,"j2";
      `ring_neg r (ring_add r (ring_mul r t1 i1) (ring_mul r t2 i2)):A`,"j3"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_add r (ring_mul r t1 (ring_mul r t2 s3))
         (ring_add r (ring_mul r t1 (ring_mul r t3 s2))
            (ring_mul r t2 (ring_mul r t3 s1))):A`,"ei";
      `ring_pow r ni 3:A`,"p2";
      `ring_add r
         (ring_add r
            (ring_sub r
               (ring_mul r (ring_of_num r 2) (ring_mul r l (ring_pow r ni 2)))
               (ring_mul r (ring_mul r a1 ni)
                  (ring_add r (ring_1 r) (ring_mul r n ni))))
            (ring_mul r (ring_mul r a3 (ring_mul r l ni))
               (ring_add r (ring_1 r) (ring_mul r n ni))))
         (ring_mul r a4
            (ring_add r (ring_1 r)
               (ring_add r (ring_mul r n ni)
                  (ring_mul r (ring_pow r n 2) (ring_pow r ni 2))))):A`,"jn";
      `ring_neg r (ring_mul r (ring_mul r t2 t3) (ring_mul r i2 i3)):A`,"j1";
      `ring_neg r (ring_mul r (ring_mul r t1 t3) (ring_mul r i1 i3)):A`,"j2";
      `ring_neg r (ring_mul r (ring_mul r t1 t2) (ring_mul r i1 i2)):A`,"j3"];
    LSM_COMBO_TAC `r:A ring`
     [`ring_mul r t1 (ring_mul r t2 t3):A`,"ei";
      `ring_pow r ni 3:A`,"p3";
      `ring_sub r
         (ring_add r (ring_pow r ni 2)
            (ring_mul r (ring_mul r a3 ni)
               (ring_add r (ring_1 r) (ring_mul r n ni))))
         (ring_mul r a6
            (ring_add r (ring_1 r)
               (ring_add r (ring_mul r n ni)
                  (ring_mul r (ring_pow r n 2)
                     (ring_pow r ni 2))))):A`,"jn"]]);;

(* ------------------------------------------------------------------------- *)
(* From the (t,s) line to ec_add: the non-vertical case n <> 0 and the       *)
(* vertical case n = 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let TVA_MUL3_NZ = prove
 (`!(k:A ring) x y z.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ ring_mul k (ring_mul k x y) z = ring_1 k
        ==> ~(x = ring_0 k) /\ ~(y = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let TVA_LINE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 t1 t2 t3 s1 s2 s3 l n d x1 y1 x2 y2.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        t1 IN ring_carrier k /\ t2 IN ring_carrier k /\ t3 IN ring_carrier k /\
        l IN ring_carrier k /\ n IN ring_carrier k /\ d IN ring_carrier k /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k /\ ~(n = ring_0 k) /\
        s1 = ring_add k (ring_mul k l t1) n /\
        s2 = ring_add k (ring_mul k l t2) n /\
        s3 = ring_add k (ring_mul k l t3) n /\
        ring_mul k s1 y1 = ring_1 k /\ ring_mul k s2 y2 = ring_1 k /\
        x1 = ring_mul k t1 y1 /\ x2 = ring_mul k t2 y2 /\
        d =
        ring_add k (ring_1 k)
          (ring_add k (ring_mul k a2 l)
             (ring_add k (ring_mul k a4 (ring_pow k l 2))
                (ring_mul k a6 (ring_pow k l 3)))) /\
        ring_mul k d (ring_add k t1 (ring_add k t2 t3)) =
        ring_sub k
          (ring_add k (ring_mul k a1 l) (ring_mul k a3 (ring_pow k l 2)))
          (ring_add k (ring_mul k a2 n)
             (ring_add k
                (ring_mul k (ring_of_num k 2) (ring_mul k a4 (ring_mul k l n)))
                (ring_mul k (ring_of_num k 3)
                   (ring_mul k a6 (ring_mul k (ring_pow k l 2) n))))) /\
        ring_mul k d
          (ring_add k (ring_mul k t1 t2)
             (ring_add k (ring_mul k t1 t3) (ring_mul k t2 t3))) =
        ring_neg k
          (ring_sub k
             (ring_add k l
                (ring_add k (ring_mul k a1 n)
                   (ring_mul k (ring_of_num k 2)
                      (ring_mul k a3 (ring_mul k l n)))))
             (ring_add k (ring_mul k a4 (ring_pow k n 2))
                (ring_mul k (ring_of_num k 3)
                   (ring_mul k a6 (ring_mul k l (ring_pow k n 2)))))) /\
        ring_mul k d (ring_mul k t1 (ring_mul k t2 t3)) =
        ring_sub k (ring_add k n (ring_mul k a3 (ring_pow k n 2)))
          (ring_mul k a6 (ring_pow k n 3))
        ==> ~(s3 = ring_0 k) /\
            ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            ec_neg(k,a1,a2,a3,a4,a6)
              (SOME(ring_mul k t3 (ring_inv k s3),ring_inv k s3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `s3:A`;
                 `l:A`; `n:A`; `d:A`] TVA_SYM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `s1 IN ring_carrier k /\ s2 IN ring_carrier k /\
    (s3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s3 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:A`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_mul k s1 (ring_mul k s2 s3):A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `s1:A`; `ring_mul k s2 s3:A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `s2:A`; `s3:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; ARITH_EQ] THEN
    SMT_TAC[];
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `s3:A`;
                 `l:A`; `n:A`; `d:A`; `y1:A`; `y2:A`; `ring_inv k s3:A`;
                 `ring_inv k n:A`] TVA_VIETA_INV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (MATCH_MP_TAC FIELD_MUL_RINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC));
    STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `x1:A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `x2:A`)) THEN
  MATCH_MP_TAC EC_LINE_SUM_MULT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_neg k l) (ring_inv k n):A`; `ring_inv k n:A`] THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC));;

let TVA_NODE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 t1 t2 t3 s1 s2 l n d x1 y1 x2 y2.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        t1 IN ring_carrier k /\ t2 IN ring_carrier k /\ t3 IN ring_carrier k /\
        l IN ring_carrier k /\ n IN ring_carrier k /\ d IN ring_carrier k /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k /\
        n = ring_0 k /\ ~(d = ring_0 k) /\
        s1 = ring_add k (ring_mul k l t1) n /\
        s2 = ring_add k (ring_mul k l t2) n /\
        ring_mul k s1 y1 = ring_1 k /\ ring_mul k s2 y2 = ring_1 k /\
        x1 = ring_mul k t1 y1 /\ x2 = ring_mul k t2 y2 /\
        ring_mul k d (ring_add k t1 (ring_add k t2 t3)) =
        ring_sub k
          (ring_add k (ring_mul k a1 l) (ring_mul k a3 (ring_pow k l 2)))
          (ring_add k (ring_mul k a2 n)
             (ring_add k
                (ring_mul k (ring_of_num k 2) (ring_mul k a4 (ring_mul k l n)))
                (ring_mul k (ring_of_num k 3)
                   (ring_mul k a6 (ring_mul k (ring_pow k l 2) n))))) /\
        ring_mul k d
          (ring_add k (ring_mul k t1 t2)
             (ring_add k (ring_mul k t1 t3) (ring_mul k t2 t3))) =
        ring_neg k
          (ring_sub k
             (ring_add k l
                (ring_add k (ring_mul k a1 n)
                   (ring_mul k (ring_of_num k 2)
                      (ring_mul k a3 (ring_mul k l n)))))
             (ring_add k (ring_mul k a4 (ring_pow k n 2))
                (ring_mul k (ring_of_num k 3)
                   (ring_mul k a6 (ring_mul k l (ring_pow k n 2)))))) /\
        ring_mul k d (ring_mul k t1 (ring_mul k t2 t3)) =
        ring_sub k (ring_add k n (ring_mul k a3 (ring_pow k n 2)))
          (ring_mul k a6 (ring_pow k n 3))
        ==> ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = NONE`,
  REPEAT GEN_TAC THEN
  LSM_LABEL_TAC ["fk"; "ca1"; "ca2"; "ca3"; "ca4"; "ca6"; "ct1"; "ct2"; "ct3";
                 "cl"; "cn"; "cd"; "cy1"; "cy2"; "n0"; "d0"; "s1"; "s2";
                 "j1"; "j2"; "x1"; "x2"; "hE"; "h2"; "h3"] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST_ALL_TAC)
   ["n0"; "s1"; "s2"; "x1"; "x2"] THEN
  SUBGOAL_THEN `ring_mul k (ring_mul k l t1) y1 = ring_1 (k:A ring)`
  (LABEL_TAC "k1") THENL
   [REMOVE_THEN "j1" MP_TAC THEN ZCC_PURE_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_mul k l t2) y2 = ring_1 (k:A ring)`
  (LABEL_TAC "k2") THENL
   [REMOVE_THEN "j2" MP_TAC THEN ZCC_PURE_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d (ring_mul k t1 (ring_mul k t2 t3)) = ring_0 (k:A ring)`
  (LABEL_TAC "k3") THENL
   [REMOVE_THEN "h3" MP_TAC THEN ZCC_PURE_RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `t1:A`; `y1:A`] TVA_MUL3_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `t2:A`; `y2:A`] TVA_MUL3_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t3 = ring_0 (k:A ring)` SUBST_ALL_TAC THENL
   [USE_THEN "k3" MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_mul k t1 (ring_mul k t2 t3):A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `t1:A`; `ring_mul k t2 t3:A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `t2:A`; `t3:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d (ring_add k t1 t2) =
    ring_add k (ring_mul k a1 l) (ring_mul k a3 (ring_pow k l 2)) /\
    ring_mul k d (ring_mul k t1 t2) = ring_neg k (l:A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "k4") (LABEL_TAC "k5")) THENL
   [CONJ_TAC THENL
     [REMOVE_THEN "hE" MP_TAC THEN ZCC_PURE_RING_TAC;
      REMOVE_THEN "h2" MP_TAC THEN ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1
       (ring_mul k t2 y2)) a3)))
     (ring_mul k d (ring_mul k l (ring_mul k t1 t2))) = ring_0 (k:A ring)`
  MP_TAC THENL
   [LSM_COMBO_TAC `k:A ring`
     [`ring_mul k d t2:A`,"k1";
      `ring_add k (ring_mul k d t1) (ring_mul k a1 (ring_mul k d
         (ring_mul k t1 t2))):A`,"k2";
      `ring_1 k:A`,"k4";
      `ring_add k a1 (ring_mul k a3 l):A`,"k5"];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1
      (ring_mul k t2 y2)) a3)) = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1
         (ring_mul k t2 y2)) a3)):A`;
      `ring_mul k d (ring_mul k l (ring_mul k t1 t2)):A`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k t1 y1 = ring_mul k t2 (y2:A)` ASSUME_TAC THENL
   [LSM_COMBO_TAC `k:A ring`
     [`ring_mul k t2 y2:A`,"k1"; `ring_neg k (ring_mul k t1 y1):A`,"k2"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_add]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the coordinates t = x / y and s = 1 / y.              *)
(* ------------------------------------------------------------------------- *)

let TVA_ID_TINV = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t s w.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t IN ring_carrier r /\
        s IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r t w = ring_1 r /\
        ring_add r s
          (ring_add r (ring_mul r a1 (ring_mul r t s))
             (ring_mul r a3 (ring_pow r s 2))) =
        ring_add r (ring_pow r t 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t 2) s))
             (ring_add r (ring_mul r a4 (ring_mul r t (ring_pow r s 2)))
                (ring_mul r a6 (ring_pow r s 3))))
        ==> ring_1 r =
            ring_sub r
              (ring_add r (ring_mul r s (ring_pow r w 3))
                 (ring_add r (ring_mul r a1 (ring_mul r s (ring_pow r w 2)))
                    (ring_mul r a3
                       (ring_mul r (ring_pow r s 2) (ring_pow r w 3)))))
              (ring_add r (ring_mul r a2 (ring_mul r s w))
                 (ring_add r
                    (ring_mul r a4
                       (ring_mul r (ring_pow r s 2) (ring_pow r w 2)))
                    (ring_mul r a6
                       (ring_mul r (ring_pow r s 3) (ring_pow r w 3)))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TVA_ID_TCUBE = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t s.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t IN ring_carrier r /\
        s IN ring_carrier r /\
        ring_add r s
          (ring_add r (ring_mul r a1 (ring_mul r t s))
             (ring_mul r a3 (ring_pow r s 2))) =
        ring_add r (ring_pow r t 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t 2) s))
             (ring_add r (ring_mul r a4 (ring_mul r t (ring_pow r s 2)))
                (ring_mul r a6 (ring_pow r s 3))))
        ==> ring_pow r t 3 =
            ring_sub r
              (ring_add r s
                 (ring_add r (ring_mul r a1 (ring_mul r t s))
                    (ring_mul r a3 (ring_pow r s 2))))
              (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t 2) s))
                 (ring_add r (ring_mul r a4 (ring_mul r t (ring_pow r s 2)))
                    (ring_mul r a6 (ring_pow r s 3))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TVA_ID_U0 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 t s.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ t IN ring_carrier r /\
        s IN ring_carrier r /\
        ring_add r s
          (ring_add r (ring_mul r a1 (ring_mul r t s))
             (ring_mul r a3 (ring_pow r s 2))) =
        ring_add r (ring_pow r t 3)
          (ring_add r (ring_mul r a2 (ring_mul r (ring_pow r t 2) s))
             (ring_add r (ring_mul r a4 (ring_mul r t (ring_pow r s 2)))
                (ring_mul r a6 (ring_pow r s 3))))
        ==> ring_mul r s
              (ring_add r (ring_1 r)
                 (ring_sub r (ring_add r (ring_mul r a1 t) (ring_mul r a3 s))
                    (ring_add r (ring_mul r a2 (ring_pow r t 2))
                       (ring_add r (ring_mul r a4 (ring_mul r t s))
                          (ring_mul r a6 (ring_pow r s 2)))))) =
            ring_pow r t 3`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TVA_ID_XINV = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 x y z.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r x z = ring_1 r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
             (ring_add r (ring_mul r a4 x) a6))
        ==> ring_1 r =
            ring_sub r
              (ring_add r (ring_mul r (ring_pow r y 2) (ring_pow r z 3))
                 (ring_add r (ring_mul r a1 (ring_mul r y (ring_pow r z 2)))
                    (ring_mul r a3 (ring_mul r y (ring_pow r z 3)))))
              (ring_add r (ring_mul r a2 z)
                 (ring_add r (ring_mul r a4 (ring_pow r z 2))
                    (ring_mul r a6 (ring_pow r z 3))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TVA_ID_YINV = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 x y z.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r y z = ring_1 r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
             (ring_add r (ring_mul r a4 x) a6))
        ==> ring_add r z
              (ring_add r (ring_mul r a1 (ring_mul r (ring_mul r x z) z))
                 (ring_mul r a3 (ring_pow r z 2))) =
            ring_add r (ring_pow r (ring_mul r x z) 3)
              (ring_add r
                 (ring_mul r a2 (ring_mul r (ring_pow r (ring_mul r x z) 2) z))
                 (ring_add r
                    (ring_mul r a4
                       (ring_mul r (ring_mul r x z) (ring_pow r z 2)))
                    (ring_mul r a6 (ring_pow r z 3))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valuation facts: 1 + m consists of units, points with x outside v,        *)
(* s = t^3 u for a unit u, and x outside v for the third point.              *)
(* ------------------------------------------------------------------------- *)

let TVA_UNIT = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN m
        ==> ring_add k (ring_1 k) x IN v /\
            ~(ring_add k (ring_1 k) x IN m) /\
            ~(ring_add k (ring_1 k) x = ring_0 k) /\
            ring_inv k (ring_add k (ring_1 k) x) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) x IN (v:A->bool)` ASSUME_TAC THENL
   [MRA_MEM_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(ring_add k (ring_1 k) x IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 k = ring_sub k (ring_add k (ring_1 k) x) (x:A)`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; MRA_MEM_TAC];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC ZCC_VAL_UNIT THEN EXISTS_TAC `m:A->bool` THEN
  ASM_REWRITE_TAC[]);;

let TVA_TS_UNIT = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 t s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        t IN m /\ s IN m /\
        ring_add k s
          (ring_add k (ring_mul k a1 (ring_mul k t s))
             (ring_mul k a3 (ring_pow k s 2))) =
        ring_add k (ring_pow k t 3)
          (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t 2) s))
             (ring_add k (ring_mul k a4 (ring_mul k t (ring_pow k s 2)))
                (ring_mul k a6 (ring_pow k s 3))))
        ==> ?u. u IN v /\ s = ring_mul k (ring_pow k t 3) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ t IN ring_carrier k /\
    (s:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
        (ring_add k (ring_mul k a2 (ring_pow k t 2))
          (ring_add k (ring_mul k a4 (ring_mul k t s))
             (ring_mul k a6 (ring_pow k s 2)))):A`] TVA_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; STRIP_TAC] THEN
  EXISTS_TAC
   `ring_inv k
     (ring_add k (ring_1 k)
        (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
          (ring_add k (ring_mul k a2 (ring_pow k t 2))
            (ring_add k (ring_mul k a4 (ring_mul k t s))
               (ring_mul k a6 (ring_pow k s 2)))))):A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
   `ring_add k (ring_1 k)
       (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
         (ring_add k (ring_mul k a2 (ring_pow k t 2))
           (ring_add k (ring_mul k a4 (ring_mul k t s))
              (ring_mul k a6 (ring_pow k s 2))))):A`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
   `ring_add k (ring_1 k)
       (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
         (ring_add k (ring_mul k a2 (ring_pow k t 2))
           (ring_add k (ring_mul k a4 (ring_mul k t s))
              (ring_mul k a6 (ring_pow k s 2))))):A`] RING_INV) THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t:A`; `s:A`] TVA_ID_U0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k
     (ring_add k (ring_1 k)
        (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
          (ring_add k (ring_mul k a2 (ring_pow k t 2))
            (ring_add k (ring_mul k a4 (ring_mul k t s))
               (ring_mul k a6 (ring_pow k s 2)))))):A`,`iu:A`) THEN
  GEN_TAC THEN DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ZCC_PURE_RING_TAC);;

let TVA_TS_NOTIN = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 t s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        t IN m /\ s IN m /\ ~(s = ring_0 k) /\
        ring_add k s
          (ring_add k (ring_mul k a1 (ring_mul k t s))
             (ring_mul k a3 (ring_pow k s 2))) =
        ring_add k (ring_pow k t 3)
          (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t 2) s))
             (ring_add k (ring_mul k a4 (ring_mul k t (ring_pow k s 2)))
                (ring_mul k a6 (ring_pow k s 3))))
        ==> ~(ring_mul k t (ring_inv k s) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ t IN ring_carrier k /\
    (s:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
        (ring_add k (ring_mul k a2 (ring_pow k t 2))
          (ring_add k (ring_mul k a4 (ring_mul k t s))
             (ring_mul k a6 (ring_pow k s 2)))):A`] TVA_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t:A`; `s:A`] TVA_ID_U0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC
   `~((ring_add k (ring_1 k)
         (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
           (ring_add k (ring_mul k a2 (ring_pow k t 2))
             (ring_add k (ring_mul k a4 (ring_mul k t s))
                (ring_mul k a6 (ring_pow k s 2)))))) IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k)
       (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
         (ring_add k (ring_mul k a2 (ring_pow k t 2))
           (ring_add k (ring_mul k a4 (ring_mul k t s))
              (ring_mul k a6 (ring_pow k s 2))))) =
    ring_mul k (ring_pow k t 2) (ring_mul k t (ring_inv k s)):A`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A`] RING_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul k s
       (ring_add k (ring_1 k)
          (ring_sub k (ring_add k (ring_mul k a1 t) (ring_mul k a3 s))
            (ring_add k (ring_mul k a2 (ring_pow k t 2))
              (ring_add k (ring_mul k a4 (ring_mul k t s))
                 (ring_mul k a6 (ring_pow k s 2)))))) =
      ring_pow k t 3:A` THEN
    SPEC_TAC(`ring_inv k s:A`,`i:A`) THEN GEN_TAC THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ZCC_PURE_RING_TAC;
    MRA_MEM_TAC]);;

let TVA_POINT = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y t s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(x IN v) /\
        t = ring_div k x y /\ s = ring_inv k y
        ==> ~(y = ring_0 k) /\ s IN m /\ t IN m /\
            ring_add k s
              (ring_add k (ring_mul k a1 (ring_mul k t s))
                 (ring_mul k a3 (ring_pow k s 2))) =
            ring_add k (ring_pow k t 3)
              (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t 2) s))
                 (ring_add k (ring_mul k a4 (ring_mul k t (ring_pow k s 2)))
                    (ring_mul k a6 (ring_pow k s 3))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "cv" o check (is_eq o concl)) THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ (a6:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    MRA_VAL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((y:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `ring_inv k x:A`] TVA_ID_XINV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    MRA_VAL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ring_inv k y:A`] TVA_ID_YINV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv k y IN ring_carrier k /\
    ring_mul k x (ring_inv k y) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = ring_inv k (y:A)` THEN
  ABBREV_TAC `t = ring_mul k x (s:A)` THEN
  SUBGOAL_THEN `(t:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`]
      MRA_VAL_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `t:A`; `s:A`; `ring_inv k t:A`] TVA_ID_TINV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`; `3:num`]
    MRA_VAL_POW_M) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t:A`; `s:A`] TVA_ID_TCUBE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MRA_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The levels of the chord: l = c^2 L, n = c^3 N, t3 = c T3,                 *)
(* s3 = c^3 S3 and t1 + t2 + t3 = c^2 ee with L, N, T3, S3, ee in v.         *)
(* ------------------------------------------------------------------------- *)

let TVA_TS_CORE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 c t1 s1 t2 s2 T1 T2 S1 S2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\ c IN m /\
        T1 IN v /\ T2 IN v /\ S1 IN v /\ S2 IN v /\
        t1 = ring_mul k c T1 /\ t2 = ring_mul k c T2 /\
        s1 = ring_mul k (ring_pow k c 3) S1 /\
        s2 = ring_mul k (ring_pow k c 3) S2 /\
        ring_add k s1
          (ring_add k (ring_mul k a1 (ring_mul k t1 s1))
             (ring_mul k a3 (ring_pow k s1 2))) =
        ring_add k (ring_pow k t1 3)
          (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t1 2) s1))
             (ring_add k (ring_mul k a4 (ring_mul k t1 (ring_pow k s1 2)))
                (ring_mul k a6 (ring_pow k s1 3)))) /\
        ring_add k s2
          (ring_add k (ring_mul k a1 (ring_mul k t2 s2))
             (ring_mul k a3 (ring_pow k s2 2))) =
        ring_add k (ring_pow k t2 3)
          (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t2 2) s2))
             (ring_add k (ring_mul k a4 (ring_mul k t2 (ring_pow k s2 2)))
                (ring_mul k a6 (ring_pow k s2 3))))
        ==> ?l n d t3 s3 ee T3 S3.
              l IN ring_carrier k /\ n IN ring_carrier k /\
              d IN ring_carrier k /\ t3 IN ring_carrier k /\
              ~(d = ring_0 k) /\
              s1 = ring_add k (ring_mul k l t1) n /\
              s2 = ring_add k (ring_mul k l t2) n /\
              s3 = ring_add k (ring_mul k l t3) n /\
              d =
              ring_add k (ring_1 k)
                (ring_add k (ring_mul k a2 l)
                   (ring_add k (ring_mul k a4 (ring_pow k l 2))
                      (ring_mul k a6 (ring_pow k l 3)))) /\
              ring_mul k d (ring_add k t1 (ring_add k t2 t3)) =
              ring_sub k
                (ring_add k (ring_mul k a1 l) (ring_mul k a3 (ring_pow k l 2)))
                (ring_add k (ring_mul k a2 n)
                   (ring_add k
                      (ring_mul k (ring_of_num k 2)
                         (ring_mul k a4 (ring_mul k l n)))
                      (ring_mul k (ring_of_num k 3)
                         (ring_mul k a6 (ring_mul k (ring_pow k l 2) n))))) /\
              ring_mul k d
                (ring_add k (ring_mul k t1 t2)
                   (ring_add k (ring_mul k t1 t3) (ring_mul k t2 t3))) =
              ring_neg k
                (ring_sub k
                   (ring_add k l
                      (ring_add k (ring_mul k a1 n)
                         (ring_mul k (ring_of_num k 2)
                            (ring_mul k a3 (ring_mul k l n)))))
                   (ring_add k (ring_mul k a4 (ring_pow k n 2))
                      (ring_mul k (ring_of_num k 3)
                         (ring_mul k a6 (ring_mul k l (ring_pow k n 2)))))) /\
              ring_mul k d (ring_mul k t1 (ring_mul k t2 t3)) =
              ring_sub k (ring_add k n (ring_mul k a3 (ring_pow k n 2)))
                (ring_mul k a6 (ring_pow k n 3)) /\
              ring_add k s3
                (ring_add k (ring_mul k a1 (ring_mul k t3 s3))
                   (ring_mul k a3 (ring_pow k s3 2))) =
              ring_add k (ring_pow k t3 3)
                (ring_add k (ring_mul k a2 (ring_mul k (ring_pow k t3 2) s3))
                   (ring_add k
                      (ring_mul k a4 (ring_mul k t3 (ring_pow k s3 2)))
                      (ring_mul k a6 (ring_pow k s3 3)))) /\
              ee IN v /\ T3 IN v /\ S3 IN v /\
              ring_add k t1 (ring_add k t2 t3) =
              ring_mul k (ring_pow k c 2) ee /\
              t3 = ring_mul k c T3 /\
              s3 = ring_mul k (ring_pow k c 3) S3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ c IN ring_carrier k /\
    T1 IN ring_carrier k /\ T2 IN ring_carrier k /\ S1 IN ring_carrier k /\
    (S2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `t1 IN ring_carrier k /\ t2 IN ring_carrier k /\ s1 IN ring_carrier k /\
    (s2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"; "s1"; "s2"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t1 IN m /\ t2 IN m /\ s1 IN m /\ (s2:A) IN m`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"; "s1"; "s2"] THEN
    REPEAT CONJ_TAC THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "c2" o check (fun th -> is_eq(concl th) &&
    free_in `s2:A` (concl th) && not(is_var(rhs(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "c1" o check (fun th -> is_eq(concl th) &&
    free_in `s1:A` (concl th) && not(is_var(rhs(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t1:A`; `s1:A`; `t2:A`; `s2:A`] TVA_CHORD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ch")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_sub k
      (ring_add k (ring_mul k a1 t2) (ring_mul k a3 (ring_add k s1 s2)))
      (ring_add k (ring_mul k a2 (ring_pow k t2 2))
         (ring_add k (ring_mul k a4 (ring_mul k t2 (ring_add k s1 s2)))
            (ring_mul k a6
               (ring_add k (ring_pow k s1 2)
                  (ring_add k (ring_mul k s1 s2) (ring_pow k s2 2)))))):A`]
    TVA_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_add k (ring_1 k)
      (ring_sub k
        (ring_add k (ring_mul k a1 t2) (ring_mul k a3 (ring_add k s1 s2)))
        (ring_add k (ring_mul k a2 (ring_pow k t2 2))
           (ring_add k (ring_mul k a4 (ring_mul k t2 (ring_add k s1 s2)))
              (ring_mul k a6
                 (ring_add k (ring_pow k s1 2)
                    (ring_add k (ring_mul k s1 s2) (ring_pow k s2 2))))))):A`]
    FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN(LABEL_TAC "uu")] THEN
  ABBREV_TAC
   `iU = ring_inv k
      (ring_add k (ring_1 k)
        (ring_sub k
          (ring_add k (ring_mul k a1 t2) (ring_mul k a3 (ring_add k s1 s2)))
          (ring_add k (ring_mul k a2 (ring_pow k t2 2))
             (ring_add k (ring_mul k a4 (ring_mul k t2 (ring_add k s1 s2)))
                (ring_mul k a6
                   (ring_add k (ring_pow k s1 2)
                      (ring_add k (ring_mul k s1 s2)
                         (ring_pow k s2 2)))))))):A` THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_add k
      (ring_add k (ring_pow k T1 2)
         (ring_add k (ring_mul k T1 T2) (ring_pow k T2 2)))
      (ring_sub k
         (ring_add k
            (ring_mul k a2
               (ring_mul k (ring_pow k c 2)
                  (ring_mul k S1 (ring_add k T1 T2))))
            (ring_mul k a4 (ring_mul k (ring_pow k c 4) (ring_pow k S1 2))))
         (ring_mul k a1 (ring_mul k c S1)))) iU IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `L = ring_mul k
     (ring_add k
      (ring_add k (ring_pow k T1 2)
         (ring_add k (ring_mul k T1 T2) (ring_pow k T2 2)))
      (ring_sub k
         (ring_add k
            (ring_mul k a2
               (ring_mul k (ring_pow k c 2)
                  (ring_mul k S1 (ring_add k T1 T2))))
            (ring_mul k a4 (ring_mul k (ring_pow k c 4) (ring_pow k S1 2))))
         (ring_mul k a1 (ring_mul k c S1)))) (iU:A)` THEN
  SUBGOAL_THEN `ring_sub k S1 (ring_mul k L T1) IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `N = ring_sub k S1 (ring_mul k L (T1:A))` THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k c 2) L IN (m:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `l = ring_mul k (ring_pow k c 2) (L:A)` THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k c 3) N IN (m:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `n = ring_mul k (ring_pow k c 3) (N:A)` THEN
  SUBGOAL_THEN
   `iU IN ring_carrier k /\ L IN ring_carrier k /\ N IN ring_carrier k /\
    l IN ring_carrier k /\ (n:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s1 = ring_add k (ring_mul k l t1) (n:A)` (LABEL_TAC "q1") THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "t1"; "l"; "n"; "N"] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k l
     (ring_add k (ring_1 k)
       (ring_sub k
         (ring_add k (ring_mul k a1 t2) (ring_mul k a3 (ring_add k s1 s2)))
         (ring_add k (ring_mul k a2 (ring_pow k t2 2))
            (ring_add k (ring_mul k a4 (ring_mul k t2 (ring_add k s1 s2)))
               (ring_mul k a6
                  (ring_add k (ring_pow k s1 2)
                     (ring_add k (ring_mul k s1 s2) (ring_pow k s2 2)))))))) =
    ring_add k
      (ring_add k (ring_pow k t1 2)
         (ring_add k (ring_mul k t1 t2) (ring_pow k t2 2)))
      (ring_sub k
         (ring_add k (ring_mul k a2 (ring_mul k s1 (ring_add k t1 t2)))
            (ring_mul k a4 (ring_pow k s1 2)))
         (ring_mul k a1 (s1:A)))`
  (LABEL_TAC "q4") THENL
   [USE_THEN "uu" MP_TAC THEN MAP_EVERY EXPAND_TAC ["l"; "L"] THEN
    MAP_EVERY EXPAND_TAC ["t1"; "t2"; "s1"; "s2"] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2 = ring_add k (ring_mul k l t2) (n:A)` (LABEL_TAC "q2") THENL
   [LSM_COMBO_TAC `k:A ring`
     [`iU:A`,"ch";
      `ring_neg k (ring_mul k (ring_sub k t2 t1) iU):A`,"q4";
      `ring_sub k (ring_mul k (ring_sub k t2 t1) l) (ring_sub k s2 s1):A`,
      "uu";
      `ring_1 k:A`,"q1"];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_add k (ring_mul k a2 l)
      (ring_add k (ring_mul k a4 (ring_pow k l 2))
         (ring_mul k a6 (ring_pow k l 3))):A`] TVA_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_add k (ring_1 k)
      (ring_add k (ring_mul k a2 l)
        (ring_add k (ring_mul k a4 (ring_pow k l 2))
           (ring_mul k a6 (ring_pow k l 3)))):A`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN(LABEL_TAC "dd")] THEN
  ABBREV_TAC
   `iA = ring_inv k
     (ring_add k (ring_1 k)
       (ring_add k (ring_mul k a2 l)
         (ring_add k (ring_mul k a4 (ring_pow k l 2))
            (ring_mul k a6 (ring_pow k l 3))))):A` THEN
  ABBREV_TAC
   `d = ring_add k (ring_1 k)
         (ring_add k (ring_mul k a2 l)
           (ring_add k (ring_mul k a4 (ring_pow k l 2))
              (ring_mul k a6 (ring_pow k l 3)))):A` THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_sub k
       (ring_add k (ring_mul k a1 L)
          (ring_mul k a3 (ring_mul k (ring_pow k c 2) (ring_pow k L 2))))
       (ring_add k (ring_mul k a2 (ring_mul k c N))
          (ring_add k
             (ring_mul k (ring_of_num k 2)
                (ring_mul k a4 (ring_mul k (ring_pow k c 3) (ring_mul k L N))))
             (ring_mul k (ring_of_num k 3)
                (ring_mul k a6
                   (ring_mul k (ring_pow k c 5)
                      (ring_mul k (ring_pow k L 2) N))))))) iA IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ee = ring_mul k
     (ring_sub k
       (ring_add k (ring_mul k a1 L)
          (ring_mul k a3 (ring_mul k (ring_pow k c 2) (ring_pow k L 2))))
       (ring_add k (ring_mul k a2 (ring_mul k c N))
          (ring_add k
             (ring_mul k (ring_of_num k 2)
                (ring_mul k a4 (ring_mul k (ring_pow k c 3) (ring_mul k L N))))
             (ring_mul k (ring_of_num k 3)
                (ring_mul k a6
                   (ring_mul k (ring_pow k c 5)
                      (ring_mul k (ring_pow k L 2) N))))))) (iA:A)` THEN
  SUBGOAL_THEN `ring_sub k (ring_mul k c ee) (ring_add k T1 T2) IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `T3 = ring_sub k (ring_mul k c ee) (ring_add k T1 (T2:A))` THEN
  SUBGOAL_THEN `ring_add k (ring_mul k L T3) N IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `S3 = ring_add k (ring_mul k L T3) (N:A)` THEN
  SUBGOAL_THEN
   `ring_mul k c T3 IN m /\ ring_mul k (ring_pow k c 3) S3 IN (m:A->bool)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MRA_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `t3 = ring_mul k c (T3:A)` THEN
  ABBREV_TAC `s3 = ring_mul k (ring_pow k c 3) (S3:A)` THEN
  SUBGOAL_THEN
   `d IN ring_carrier k /\ iA IN ring_carrier k /\ ee IN ring_carrier k /\
    T3 IN ring_carrier k /\ S3 IN ring_carrier k /\ t3 IN ring_carrier k /\
    (s3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k t1 (ring_add k t2 t3) = ring_mul k (ring_pow k c 2) (ee:A)`
  (LABEL_TAC "e1") THENL
   [MAP_EVERY EXPAND_TAC ["t3"; "T3"; "t1"; "t2"] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s3 = ring_add k (ring_mul k l t3) (n:A)` (LABEL_TAC "q3") THENL
   [MAP_EVERY EXPAND_TAC ["s3"; "S3"; "t3"; "l"; "n"] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d (ring_add k t1 (ring_add k t2 t3)) =
    ring_sub k
      (ring_add k (ring_mul k a1 l) (ring_mul k a3 (ring_pow k l 2)))
      (ring_add k (ring_mul k a2 n)
         (ring_add k
            (ring_mul k (ring_of_num k 2) (ring_mul k a4 (ring_mul k l n)))
            (ring_mul k (ring_of_num k 3)
               (ring_mul k a6 (ring_mul k (ring_pow k l 2) (n:A))))))`
  (LABEL_TAC "q6") THENL
   [USE_THEN "e1" SUBST1_TAC THEN USE_THEN "dd" MP_TAC THEN
    MAP_EVERY EXPAND_TAC ["ee"; "l"; "n"] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d = ring_add k (ring_1 k)
         (ring_add k (ring_mul k a2 l)
           (ring_add k (ring_mul k a4 (ring_pow k l 2))
              (ring_mul k a6 (ring_pow k l 3)))):A`
  (LABEL_TAC "qa") THENL
   [EXPAND_TAC "d" THEN REFL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `s3:A`;
                 `l:A`; `n:A`; `d:A`] TVA_CUBIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l:A`; `n:A`; `d:A`; `t3:A`; `s3:A`; `ee:A`; `T3:A`; `S3:A`] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The estimate for t(P1 + P2) = -t3 / (1 + a1 t3 + a3 s3).                  *)
(* ------------------------------------------------------------------------- *)

let TVA_EST = prove
 (`!(k:A ring) v m a1 a3 c t1 t2 t3 s3 ee T1 T2 T3 S3.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a3 IN v /\ c IN m /\ ~(c = ring_0 k) /\
        ee IN v /\ T1 IN v /\ T2 IN v /\ T3 IN v /\ S3 IN v /\
        t1 = ring_mul k c T1 /\ t2 = ring_mul k c T2 /\
        t3 = ring_mul k c T3 /\ s3 = ring_mul k (ring_pow k c 3) S3 /\
        ring_add k t1 (ring_add k t2 t3) = ring_mul k (ring_pow k c 2) ee /\
        ~(s3 = ring_0 k)
        ==> ring_div k
             (ring_sub k
               (ring_div k (ring_mul k t3 (ring_inv k s3))
                  (ring_neg k
                    (ring_add k (ring_inv k s3)
                       (ring_add k
                          (ring_mul k a1 (ring_mul k t3 (ring_inv k s3)))
                          a3))))
               (ring_add k t1 t2))
             (ring_pow k c 2) IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  FIRST_X_ASSUM(LABEL_TAC "e1" o check (fun th -> is_eq(concl th) &&
    not(is_var(rhs(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a3 IN ring_carrier k /\ c IN ring_carrier k /\
    ee IN ring_carrier k /\ T1 IN ring_carrier k /\ T2 IN ring_carrier k /\
    T3 IN ring_carrier k /\ (S3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `t1 IN ring_carrier k /\ t2 IN ring_carrier k /\ t3 IN ring_carrier k /\
    (s3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"; "t3"; "s3"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t3 IN m /\ (s3:A) IN m` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t3"; "s3"] THEN CONJ_TAC THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_add k (ring_mul k a1 t3) (ring_mul k a3 s3):A`] TVA_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_add k (ring_1 k)
       (ring_add k (ring_mul k a1 t3) (ring_mul k a3 s3)):A`]
    FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN(LABEL_TAC "uu")] THEN
  MP_TAC(ISPECL [`k:A ring`; `s3:A`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ss")] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_add k (ring_1 k)
      (ring_add k (ring_mul k a1 t3) (ring_mul k a3 s3))) IN ring_carrier k /\
    ring_inv k s3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `iU = ring_inv k (ring_add k (ring_1 k)
           (ring_add k (ring_mul k a1 t3) (ring_mul k a3 s3))):A` THEN
  ABBREV_TAC `i3 = ring_inv k (s3:A)` THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k t3 i3)
      (ring_neg k (ring_add k i3
         (ring_add k (ring_mul k a1 (ring_mul k t3 i3)) a3))) =
    ring_neg k (ring_mul k t3 (iU:A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN
     `ring_inv k (ring_neg k (ring_add k i3
         (ring_add k (ring_mul k a1 (ring_mul k t3 i3)) a3))) =
      ring_neg k (ring_mul k s3 (iU:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC;
        USE_THEN "uu" MP_TAC THEN USE_THEN "ss" MP_TAC THEN
        ZCC_PURE_RING_TAC];
      USE_THEN "ss" MP_TAC THEN ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k
     (ring_sub k (ring_neg k (ring_mul k t3 iU)) (ring_add k t1 t2))
     (ring_pow k c 2) =
    ring_neg k
     (ring_mul k iU
       (ring_add k ee
          (ring_mul k (ring_add k T1 T2)
             (ring_add k (ring_mul k a1 T3)
                (ring_mul k a3 (ring_mul k (ring_pow k c 2) (S3:A)))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
      USE_THEN "uu" MP_TAC THEN USE_THEN "e1" MP_TAC THEN
      MAP_EVERY EXPAND_TAC ["t1"; "t2"; "t3"; "s3"] THEN
      ZCC_PURE_RING_TAC];
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The addition law near O.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_VALUATION_FORMAL_ADD = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x1 y1 x2 y2 c.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 IN v) /\ ~(x2 IN v) /\
        c IN m /\ ~(c = ring_0 k) /\
        ring_div k (ring_div k x1 y1) c IN v /\
        ring_div k (ring_div k x2 y2) c IN v
        ==> ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = NONE \/
            ?x3 y3. ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
                    SOME(x3,y3) /\
                    ~(x3 IN v) /\
                    ring_div k
                     (ring_sub k (ring_div k x3 y3)
                        (ring_add k (ring_div k x1 y1) (ring_div k x2 y2)))
                     (ring_pow k c 2) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    (filter (fun th -> not(is_eq(concl th))) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ (y2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1:A,y1))` THEN
    UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2:A,y2))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`; `y1:A`;
                 `ring_div k x1 (y1:A)`; `ring_inv k (y1:A)`] TVA_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x2:A`; `y2:A`;
                 `ring_div k x2 (y2:A)`; `ring_inv k (y2:A)`] TVA_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_inv k y1) y1 = ring_1 k /\
    ring_mul k (ring_inv k y2) y2 = ring_1 k /\
    ring_mul k (ring_div k x1 y1) y1 = x1 /\
    ring_mul k (ring_div k x2 y2) y2 = x2 /\
    ring_mul k c (ring_div k (ring_div k x1 y1) c) = ring_div k x1 y1 /\
    ring_mul k c (ring_div k (ring_div k x2 y2) c) = ring_div k x2 (y2:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV; FIELD_DIV_RMUL; FIELD_DIV_LMUL; RING_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `t1 = ring_div k x1 (y1:A)` THEN
  ABBREV_TAC `t2 = ring_div k x2 (y2:A)` THEN
  ABBREV_TAC `s1 = ring_inv k (y1:A)` THEN
  ABBREV_TAC `s2 = ring_inv k (y2:A)` THEN
  ABBREV_TAC `T1 = ring_div k t1 (c:A)` THEN
  ABBREV_TAC `T2 = ring_div k t2 (c:A)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    (let h = fst(strip_comb(lhs(concl th))) in
     is_const h && mem (fst(dest_const h)) ["ring_div"; "ring_inv"])))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `t1:A`; `s1:A`]
    TVA_TS_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `u1:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `t2:A`; `s2:A`]
    TVA_TS_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `u2:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `u1 IN ring_carrier k /\ T1 IN ring_carrier k /\
                u2 IN ring_carrier k /\ (T2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k c 3) (ring_mul k (ring_pow k T1 3) u1) = (s1:A) /\
    ring_mul k (ring_pow k c 3) (ring_mul k (ring_pow k T2 3) u2) = (s2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST1_TAC o
      check (fun th -> lhs(concl th) = v))) [`s1:A`; `s2:A`] THEN
    MAP_EVERY EXPAND_TAC ["t1"; "t2"] THEN CONJ_TAC THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `c:A`;
                 `t1:A`; `s1:A`; `t2:A`; `s2:A`; `T1:A`; `T2:A`;
                 `ring_mul k (ring_pow k T1 3) (u1:A)`;
                 `ring_mul k (ring_pow k T2 3) (u2:A)`] TVA_TS_CORE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) ORELSE MRA_MEM_TAC);
    DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN
   `t1 IN ring_carrier k /\ t2 IN ring_carrier k /\
    s1 IN ring_carrier k /\ (s2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `n = ring_0 (k:A ring)` THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `l:A`; `n:A`;
                   `d:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] TVA_NODE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC));
      DISCH_THEN ACCEPT_TAC];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `t1:A`; `t2:A`; `t3:A`; `s1:A`; `s2:A`; `s3:A`; `l:A`;
                   `n:A`; `d:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] TVA_LINE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC));
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k t3 (ring_inv k s3):A`;
      `ring_neg k (ring_add k (ring_inv k s3)
         (ring_add k (ring_mul k a1 (ring_mul k t3 (ring_inv k s3))) a3)):A`]
    THEN REWRITE_TAC[ec_neg] THEN
    SUBGOAL_THEN `t3 IN m /\ (s3:A) IN m` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          concl th = `t3 = ring_mul k c T3:A`));
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          concl th = `s3 = ring_mul k (ring_pow k c 3) S3:A`))] THEN
      MRA_MEM_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `t3:A`; `s3:A`]
        TVA_TS_NOTIN) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a3:A`;
                     `c:A`; `t1:A`; `t2:A`; `t3:A`; `s3:A`; `ee:A`; `T1:A`;
                     `T2:A`; `T3:A`; `S3:A`] TVA_EST) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE
         (CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC));
        DISCH_THEN ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion integral at a valuation subring.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Points with x outside v: x, y nonzero and 1 / x, x / y, 1 / y in m.       *)
(* ------------------------------------------------------------------------- *)

(* With x u = 1 and r = y u, the curve equation times u^3 reads              *)
(* u (r^2 + a1 r + a3 r u - a2 - a4 u - a6 u^2) = 1, so r is outside v.      *)

let TVR_CURVE_UNIT = prove
 (`!k a1 a2 a3 a4 a6 x y u:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ u IN ring_carrier k /\
        ring_add k (ring_pow k y 2)
          (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 y)) =
        ring_add k (ring_pow k x 3)
          (ring_add k (ring_mul k a2 (ring_pow k x 2))
                      (ring_add k (ring_mul k a4 x) a6)) /\
        ring_mul k x u = ring_1 k
        ==> ring_mul k u
             (ring_sub k
               (ring_add k (ring_pow k (ring_mul k y u) 2)
                 (ring_add k (ring_mul k a1 (ring_mul k y u))
                   (ring_mul k a3 (ring_mul k (ring_mul k y u) u))))
               (ring_add k a2
                 (ring_add k (ring_mul k a4 u)
                             (ring_mul k a6 (ring_pow k u 2))))) =
            ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let TVR_SMALL = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(x IN v)
        ==> ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
            ring_inv k x IN m /\ ring_div k x y IN m /\ ring_inv k y IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = ring_inv k (x:A)` THEN
  SUBGOAL_THEN `(u:A) IN v /\ u IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x u = ring_1 k:A` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k y u IN (v:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `u:A`] TVR_CURVE_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_mul k y u:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_SIMP_TAC[RING_MUL; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(y = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_mul k y u = ring_0 k:A)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier k:A->bool` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k (ring_mul k y u) = ring_div k x y:A`
  (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL; RING_DIV] THEN
    REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC `ring_mul k x u = ring_1 k:A` THEN
    UNDISCH_TAC `ring_mul k y (ring_inv k y) = ring_1 k:A` THEN
    ZCC_PURE_RING_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_inv k y = ring_mul k (ring_div k x y) u:A`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC `ring_mul k x u = ring_1 k:A` THEN
    ZCC_PURE_RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Negation: t(-P) = -t / (1 + a1 t + a3 / y) is -t up to t^2 v.             *)
(* ------------------------------------------------------------------------- *)

let TVR_NEG_IDENTITY = prove
 (`!f a1 a3 x y:A.
        field f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(y = ring_0 f) /\
        ~(ring_add f (ring_1 f)
           (ring_add f (ring_mul f a1 (ring_div f x y))
                       (ring_mul f a3 (ring_inv f y))) = ring_0 f)
        ==> ring_div f
             (ring_add f
               (ring_div f x
                 (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))))
               (ring_div f x y))
             (ring_pow f (ring_div f x y) 2) =
            ring_div f (ring_add f a1 (ring_mul f a3 (ring_inv f x)))
             (ring_add f (ring_1 f)
               (ring_add f (ring_mul f a1 (ring_div f x y))
                           (ring_mul f a3 (ring_inv f y))))`,
  FIELD_TAC);;

let TVR_NEG = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(x IN v)
        ==> ring_div k
             (ring_add k
               (ring_div k x
                 (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x) a3))))
               (ring_div k x y))
             (ring_pow k (ring_div k x y) 2) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ring_add k (ring_mul k a1 (ring_div k x y))
                   (ring_mul k a3 (ring_inv k y)):A` THEN
  SUBGOAL_THEN `(e:A) IN m` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
    CONJ_TAC THEN USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN v /\ e IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) e IN (v:A->bool)` ASSUME_TAC THENL
   [ZCC_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add k (ring_1 k) e IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_sub k (ring_add k (ring_1 k) e) e:A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(e:A) IN ring_carrier k` THEN ZCC_PURE_RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_add k (ring_1 k) e:A`] ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x:A`; `y:A`]
    TVR_NEG_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_div] THEN ZCC_VIN_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The multiples jP below the order: t(jP) = j c up to c^2 v.                *)
(* ------------------------------------------------------------------------- *)

let TVR_STEP_IDENTITY = prove
 (`!r t3 c tj nn:A.
        t3 IN ring_carrier r /\ c IN ring_carrier r /\
        tj IN ring_carrier r /\ nn IN ring_carrier r
        ==> ring_div r
             (ring_sub r t3 (ring_mul r (ring_add r nn (ring_1 r)) c))
             (ring_pow r c 2) =
            ring_add r
             (ring_div r (ring_sub r t3 (ring_add r c tj)) (ring_pow r c 2))
             (ring_div r (ring_sub r tj (ring_mul r nn c)) (ring_pow r c 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `ring_inv r (ring_pow r c 2) IN ring_carrier r:A->bool`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv r (ring_pow r c 2):A`,`w:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let TVR_RATIO_IDENTITY = prove
 (`!f c t nn:A.
        field f /\ c IN ring_carrier f /\ t IN ring_carrier f /\
        nn IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_div f t c =
            ring_add f
             (ring_mul f c (ring_div f (ring_sub f t (ring_mul f nn c))
                                       (ring_pow f c 2))) nn`,
  FIELD_TAC);;

let TVR_FINAL_IDENTITY = prove
 (`!f c t nn:A.
        field f /\ c IN ring_carrier f /\ t IN ring_carrier f /\
        nn IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_mul f c
             (ring_sub f (ring_div f (ring_add f t c) (ring_pow f c 2))
                (ring_div f (ring_sub f t (ring_mul f nn c))
                            (ring_pow f c 2))) =
            ring_add f nn (ring_1 f)`,
  FIELD_TAC);;

let TVR_MULTIPLES = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(x IN v)
        ==> !j. 1 <= j /\
                (!i. 1 <= i /\ i <= j
                     ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6))
                                     (SOME(x,y)) i = NONE))
                ==> ?x' y'.
                      group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) j =
                      SOME(x',y') /\
                      ~(x' IN v) /\
                      ring_div k
                       (ring_sub k (ring_div k x' y')
                          (ring_mul k (ring_of_num k j) (ring_div k x y)))
                       (ring_pow k (ring_div k x y) 2) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "grp") THEN
  ABBREV_TAC `G = ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `c = ring_div k x y:A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (ring_pow k c 2) IN ring_carrier k:A->bool`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `~(1 <= (0:num))`];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz")) THEN
  ASM_CASES_TAC `(j:num) = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
    REWRITE_TAC[group_pow; ring_of_num] THEN ASM_REWRITE_TAC[ec_add] THEN
    SUBGOAL_THEN
     `ring_sub k c (ring_mul k (ring_add k (ring_0 k) (ring_1 k)) c) =
      ring_0 k:A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(c:A) IN ring_carrier k` THEN ZCC_PURE_RING_TAC;
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO] THEN ZCC_VIN_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~((j:num) = 0)` THEN ARITH_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN USE_THEN "nz" MATCH_MP_TAC THEN
      UNDISCH_TAC `(i:num) <= j` THEN UNDISCH_TAC `1 <= (i:num)` THEN
      ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `xj:A` (X_CHOOSE_THEN `yj:A`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `ec_curve(k,a1,a2,a3,a4,a6) (SOME(xj:A,yj))` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_pow G (SOME(x:A,y:A)) j IN group_carrier G`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (SOME(x:A,y:A)) (SUC j) =
    ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(xj,yj))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPEC `SUC j`) THEN ANTS_TAC THENL
   [ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(xj:A) IN ring_carrier k /\ yj IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(xj:A,yj))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`; `xj:A`; `yj:A`;
                 `c:A`] EC_VALUATION_FORMAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV] THEN ZCC_VIN_TAC;
      MP_TAC(ISPECL [`k:A ring`; `c:A`; `ring_div k xj yj:A`;
                     `ring_of_num k j:A`] TVR_RATIO_IDENTITY) THEN
      ASM_SIMP_TAC[RING_DIV; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
      ZCC_VIN_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2 ring_of_num] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k /\ y3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`; `SOME(xj:A,yj:A)`] EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_div k x3 y3:A`; `c:A`;
                 `ring_div k xj yj:A`; `ring_of_num k j:A`]
    TVR_STEP_IDENTITY) THEN
  ASM_SIMP_TAC[RING_DIV; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_VALUATION_INTEGRAL = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 n x y.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ODD n /\ ~(ring_of_num k n IN m) /\
        SOME(x,y) IN ec_tors(k,a1,a2,a3,a4,a6) n
        ==> x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `SOME(x:A,y:A) IN ec_tors(k,a1,a2,a3,a4,a6) n` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ring_of_num k n IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_SMALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  ASM_CASES_TAC `(n:num) = 0` THENL
   [ASM_REWRITE_TAC[CONJUNCT1 ring_of_num]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] TVR_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mul") THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "grp") THEN
  ABBREV_TAC `G = ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `c = ring_div k x y:A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(x:A,y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ABBREV_TAC `d = group_element_order G (SOME(x:A,y:A))` THEN
  SUBGOAL_THEN `(d:num) divides n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`; `n:num`]
      GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((d:num) = 0) /\ ~((d:num) = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(d:num) divides n` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`]
        GROUP_ELEMENT_ORDER_EQ_1) THEN
      ASM_REWRITE_TAC[option_DISTINCT]];
    ALL_TAC] THEN
  REMOVE_THEN "mul" (MP_TAC o SPEC `(d:num) - 1`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~((d:num) = 0)`; `~((d:num) = 1)`] THEN
      ARITH_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`; `i:num`]
        GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      MAP_EVERY UNDISCH_TAC
       [`1 <= (i:num)`; `(i:num) <= d - 1`; `~((d:num) = 0)`] THEN
      ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `ec_neg(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A)) = SOME(x':A,y':A)`
  MP_TAC THENL
   [SUBGOAL_THEN `group_pow G (SOME(x:A,y:A)) (SUC(d - 1)) = NONE`
    MP_TAC THENL
     [SUBGOAL_THEN `SUC(d - 1) = d` SUBST1_TAC THENL
       [UNDISCH_TAC `~((d:num) = 0)` THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`]
        GROUP_POW_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`;
                   `SOME(x':A,y':A)`] GROUP_LINV_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `group_pow G (SOME(x:A,y:A)) (d - 1) IN group_carrier G`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (SUBST_ALL_TAC o SYM)) THEN
  ABBREV_TAC
   `t = ring_div k x
         (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x) a3))):A` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `t:A`; `ring_of_num k (d - 1):A`]
    TVR_FINAL_IDENTITY) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SUBGOAL_THEN `ring_add k (ring_of_num k (d - 1)) (ring_1 k) =
                ring_of_num k d:A` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ring_of_num)] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~((d:num) = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num k d IN (m:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(d:num) divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectorsval_iface;;
type_invention_error := ellport_ectorsval_tie;;
