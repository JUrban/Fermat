(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE KERNEL OF THE           *)
(* SPECIALIZATION AND ITS COORDINATES OVER A RESIDUE CURVE OF GENUS 0.       *)
(*                                                                           *)
(* Setting: a covering curve_two_component_covering (k,l) h (v,abv,pv)       *)
(* (fb,s) (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m              *)
(* (adom,t1,t2,q,wd) (xs,xt) of FLT/mg_cover_defs.ml (function field l       *)
(* over the valued field k, two charts with one residue curve fb, m nodes).  *)
(* When fb has genus 0, l has genus t = m - 1, and t places of fb off the    *)
(* nodes of the first chart, each with a disc coordinate, give coordinates   *)
(* on K0, the group of the good classes of Pic0 l with trivial               *)
(* specialization: K0 is in bijection with the t-tuples of elements of the   *)
(* maximal ideal of v. Nothing is special to modular curves.                 *)
(*                                                                           *)
(* THE DEFINITIONS.                                                          *)
(*  component_chart_coordinate (k,l) h v fb (w,r) (dom,pm) y z   z is a disc *)
(*     coordinate of the chart at the place y of fb (the body of             *)
(*     component_chart_discs for one place: COMPONENT_CHART_DISCS_COORDINATE)*)
(*  curve_chart_fibre (dom,pm) y   the fibre {P in dom | pm P = y}           *)
(*  curve_chart_point (k,l) h (dom,pm) y z c   the place of the fibre of y   *)
(*     at which z takes the value c                                          *)
(*  curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m     *)
(*     (t,ys,ts)   A COORDINATE DATUM: t + 1 = m, the ys j (j < t) distinct  *)
(*     places of fb off nodes1, ts j a disc coordinate at ys j               *)
(*  curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) gs   K0: the good  *)
(*     classes x with curve_cover_sp x the identity (gs the node pairs)      *)
(*  curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c   the sum over  *)
(*     j < t of the place of the fibre of ys j with ts j = c j               *)
(*  curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)   the same with    *)
(*     all values 0: THE BASE DIVISOR                                        *)
(*  curve_cover_fibre_divisor (dom1,pm1) (t,ys) d   d is the sum over j < t  *)
(*     of one place of each fibre: A FIBRE DIVISOR                           *)
(*  curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts) x   the fibre        *)
(*     divisor d of a class x of K0: x is the class of d - base              *)
(*  curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j   the value   *)
(*     of ts j at the place of that divisor in the fibre of ys j             *)
(*  curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x   the largest   *)
(*     absolute value of a coordinate of x (0 if t = 0)                      *)
(*  curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)         *)
(*     (sg,tg)   a semilinear pair (sg of l over tg of k) that fixes every   *)
(*     ts j and maps every fibre of the datum into itself                    *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  The disc lemma  COMPONENT_CHART_COORDINATE_REGULAR: a function integral  *)
(*     on a chart, with a residue of order 1 at y and regular on the whole   *)
(*     fibre of y, is a disc coordinate at y (pointwise law, degree law).    *)
(*  Genus  CURVE_COVER_GENUS_ZERO_GENUS: genus l = t; Pic0 trivial at t = 0. *)
(*     CURVE_GENUS_ZERO_LSPACE_DIMENSION: Riemann-Roch at genus 0.           *)
(*  General position  CURVE_COVER_GENERAL_POSITION_EMPTY: fewer places than  *)
(*     nodes (none on the second chart) are in general position, for every   *)
(*     genus; CURVE_COVER_COORDINATES_GENERAL_POSITION for a datum;          *)
(*     CURVE_COVER_RESIDUE_CONSTANT: a function on the residue curve without *)
(*     poles is a constant.                                                  *)
(*  The base divisor and fibre divisors  CURVE_COVER_FIBRE_DIVISOR_FACTS,    *)
(*     CURVE_COVER_FIBRE_DIVISOR (good, effective, degree t, reductions sum  *)
(*     ys and 0), CURVE_COVER_FIBRE_DIVISOR_LIFT, CURVE_COVER_COORDINATES_   *)
(*     POINT, CURVE_COVER_POINT_DIVISOR_FIBRE, CURVE_COVER_BASE_DIVISOR_     *)
(*     FIBRE, CURVE_COVER_FIBRE_DIVISOR_K0 (the class of a fibre divisor -   *)
(*     base is admissible with the identity as gluing datum, so it lies in   *)
(*     K0); CURVE_COVER_CHART_DOMAINS_DISJOINT.                              *)
(*  K0  CURVE_COVER_K0_ADMISSIBLE, IN_CURVE_COVER_K0, CURVE_COVER_K0_        *)
(*     SUBGROUP (K0 is a subgroup of Pic0 l; no genus hypothesis).           *)
(*  Existence and uniqueness  CURVE_COVER_K0_FIBRE_DIVISOR_EXISTS (genus 0:  *)
(*     every class of K0 is the class of a fibre divisor - base; by the      *)
(*     section theorem CURVE_COVER_SECTION), CURVE_COVER_FIBRE_DIVISOR_      *)
(*     UNIQUE (two fibre divisors with a principal difference are equal; by  *)
(*     CURVE_COVER_NORMALIZED_FUNCTION and CURVE_COVER_FUNCTION_ONE at       *)
(*     n = 1), CURVE_COVER_K0_DIVISOR, CURVE_COVER_K0_DIVISOR_FIBRE.         *)
(*  The coordinates  CURVE_COVER_K0_COORDINATE_FIBRE, CURVE_COVER_K0_        *)
(*     COORDINATES, _COORDINATE_INJECTIVE, _COORDINATE_SURJECTIVE,           *)
(*     CURVE_COVER_K0_COORDINATE_BIJECTION, CURVE_COVER_K0_COORDINATE_ID;    *)
(*     the radius CURVE_COVER_K0_RADIUS_LE, _LT, _BOUNDS.                    *)
(*  The normal form  CURVE_COVER_NORMAL_FORM: a good principal divisor with  *)
(*     both reductions 0 is the divisor of a function integral on both       *)
(*     charts with both residues 1 and with the value 1 at a place of the    *)
(*     first annulus (no genus hypothesis).                                  *)
(*  Equivariance  CURVE_COVER_COORDINATE_AUTOMORPHISM_FIBRE, _DIVISOR,       *)
(*     _CLASS, CURVE_COVER_K0_AUTOMORPHISM (the pair maps K0 into K0, the    *)
(*     coordinates of the image class are the images under tg of the         *)
(*     coordinates), CURVE_COVER_K0_AUTOMORPHISM_FIXED (a class is fixed iff *)
(*     its coordinates are), CURVE_COVER_K0_AUTOMORPHISM_RADIUS.             *)
(*  The residue characteristic  CURVE_COVER_RESIDUE_OF_NUM (the residue map  *)
(*     s carries the natural numbers of k to those of fb), CURVE_COVER_      *)
(*     RESIDUE_CHAR (for a prime p the characteristic of fb is p exactly     *)
(*     when |p| < 1).                                                        *)
(*                                                                           *)
(* SECTIONS: the definitions; GENERAL LEMMAS;                                *)
(* 1 fibre divisors; 2 K0; 3 genus 0 and general position; 4 the coordinate  *)
(* datum; 5 the coordinates of K0; 6 the normal form; 7 equivariance; 8 the  *)
(* residue characteristic.                                                   *)
(*                                                                           *)
(* The one needs line is read as in a fresh load of that file. The text is   *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 50 theorems of this file are kept.  *)

let mg_cover_k0_saved_tie = !type_invention_error;;
(* The one needs line is read as in a fresh load of that file.               *)
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
type_invention_error := true;;

let mg_cover_k0_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE DEFINITIONS.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A disc coordinate of a chart at a place y of the residue curve: the body  *)
(* of component_chart_discs for one place and one function. z is integral    *)
(* on the chart, its residue has order 1 at y, z is regular on the fibre of  *)
(* y with values in the maximal ideal of v, and every element of the         *)
(* maximal ideal is the value of z at exactly one place of the fibre.        *)
(* ------------------------------------------------------------------------- *)

let component_chart_coordinate = new_definition
 `component_chart_coordinate (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring) (w:B->bool,r:B->C)
        (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
        (y:C->bool) (z:B) <=>
   z IN w /\ ~(r z = ring_0 fb) /\ curve_ord fb y (r z) = &1 /\
   (!P. P IN dom /\ pm P = y
        ==> z IN P /\ curve_eval (k,l) h P z IN v /\
            (curve_eval (k,l) h P z = ring_0 k \/
             ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
   (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
        ==> ?!P. P IN dom /\ pm P = y /\ curve_eval (k,l) h P z = c)`;;

(* ------------------------------------------------------------------------- *)
(* The fibre of a chart over a place y of the residue curve, and the place   *)
(* of that fibre at which the function z takes the value c.                  *)
(* ------------------------------------------------------------------------- *)

let curve_chart_point = new_definition
 `curve_chart_point (k:A ring,l:B ring) (h:A->B)
        (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
        (y:C->bool) (z:B) (c:A) =
        @P. P IN dom /\ pm P = y /\ curve_eval (k,l) h P z = c`;;

(* ------------------------------------------------------------------------- *)
(* A coordinate datum (t,ys,ts) of a covering with m nodes: t + 1 = m, the   *)
(* ys j (j < t) are distinct places of the residue curve off the nodes of    *)
(* the first chart, and ts j is a disc coordinate of the first chart at      *)
(* ys j.                                                                     *)
(* ------------------------------------------------------------------------- *)

let curve_cover_coordinates = new_definition
 `curve_cover_coordinates (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C) (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,nodes1:(C->bool)->bool,
         pm1:(B->bool)->(C->bool))
        (m:num) (t:num,ys:num->C->bool,ts:num->B) <=>
   t + 1 = m /\
   (!i j. i < t /\ j < t /\ ys i = ys j ==> i = j) /\
   (!j. j < t
        ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (ys j) /\
            ~(ys j IN nodes1) /\
            component_chart_coordinate (k,l) h v fb (w1,r1) (dom1,pm1)
              (ys j) (ts j))`;;

(* ------------------------------------------------------------------------- *)
(* K0: the good classes with trivial specialization.                         *)
(* ------------------------------------------------------------------------- *)

let curve_cover_k0 = new_definition
 `curve_cover_k0 (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (gs:(C->bool)#(C->bool)->bool) =
   {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
        curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) gs x =
        group_id (curve_glued_pic0
                   (subfield_generated fb (IMAGE s v),fb) I gs)}`;;

(* ------------------------------------------------------------------------- *)
(* The divisor of a coordinate datum with the coordinate values c j: the     *)
(* sum over j < t of the place of the fibre of ys j at which ts j takes the  *)
(* value c j. The base divisor is the one with all values 0.                 *)
(* ------------------------------------------------------------------------- *)

let curve_cover_point_divisor = new_definition
 `curve_cover_point_divisor (k:A ring,l:B ring) (h:A->B)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) (c:num->A) =
   iterate frag_add {j | j < t}
     (\j. frag_of (curve_chart_point (k,l) h (dom1,pm1)
                     (ys j) (ts j) (c j)))`;;

let curve_cover_base_divisor = new_definition
 `curve_cover_base_divisor (k:A ring,l:B ring) (h:A->B)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) =
   curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
     (\j:num. ring_0 k)`;;

(* ------------------------------------------------------------------------- *)
(* A fibre divisor: the sum over j < t of one place of each fibre.           *)
(* ------------------------------------------------------------------------- *)

let curve_cover_fibre_divisor = new_definition
 `curve_cover_fibre_divisor
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool) (d:(B->bool)frag) <=>
   ?pl. (!j. j < t ==> pl j IN dom1 /\ pm1 (pl j) = ys j) /\
        d = iterate frag_add {j | j < t} (\j. frag_of (pl j))`;;

(* ------------------------------------------------------------------------- *)
(* The fibre divisor of a class x of K0 (the one with x = [it - base]), its  *)
(* coordinates (the value of ts j at its place in the fibre of ys j), and    *)
(* the radius of x: the largest absolute value of a coordinate (0 if t = 0). *)
(* ------------------------------------------------------------------------- *)

let curve_cover_k0_divisor = new_definition
 `curve_cover_k0_divisor (k:A ring,l:B ring) (h:A->B)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) (x:(B->bool)frag->bool) =
   @d. curve_cover_fibre_divisor (dom1,pm1) (t,ys) d /\
       x = right_coset
            (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {c | curve_divisor_degree (k,l) h c = &0})
            (frag_sub d
              (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)))`;;

let curve_cover_k0_coordinate = new_definition
 `curve_cover_k0_coordinate (k:A ring,l:B ring) (h:A->B)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) (x:(B->bool)frag->bool)
        (j:num) =
   curve_eval (k,l) h
     (@P. P IN dom1 /\ pm1 P = ys j /\
          dest_frag (curve_cover_k0_divisor (k,l) h (dom1,pm1)
                       (t,ys,ts) x) P = &1)
     (ts j)`;;

let curve_cover_k0_radius = new_definition
 `curve_cover_k0_radius (k:A ring,l:B ring) (h:A->B) (abv:A->real)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) (x:(B->bool)frag->bool) =
   sup (&0 INSERT
        IMAGE (\j. abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                          (t,ys,ts) x j)) {j | j < t})`;;

(* ------------------------------------------------------------------------- *)
(* A semilinear pair (sg of l over tg of k) that fixes every coordinate      *)
(* function ts j and maps every fibre of the datum into itself.              *)
(* ------------------------------------------------------------------------- *)

let curve_cover_coordinate_automorphism = new_definition
 `curve_cover_coordinate_automorphism (k:A ring,l:B ring) (h:A->B)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (t:num,ys:num->C->bool,ts:num->B) (sg:B->B,tg:A->A) <=>
   ring_automorphism l sg /\ ring_automorphism k tg /\
   (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
   (!j. j < t
        ==> sg(ts j) = ts j /\
            (!P. P IN dom1 /\ pm1 P = ys j
                 ==> IMAGE sg P IN dom1 /\ pm1(IMAGE sg P) = ys j))`;;

(* ========================================================================= *)
(* General lemmas on Pic0, on curves of genus 0 and on one component chart   *)
(* (none of them uses a covering).                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two divisors of degree 0 have the same class in Pic0 iff their difference *)
(* is principal.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_COSET_EQ = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0
        ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d =
             right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) e <=>
             frag_sub d e IN curve_principal_divisors (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `e:(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
              FRAG_MODULE
               `frag_add (d:A frag) (frag_neg e) = frag_sub d e`] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Riemann-Roch on a curve of genus 0 over an algebraically closed field:    *)
(* dim L(d) = deg d + 1 for deg d >= 0, and L(d) = 0 for deg d < 0.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENUS_ZERO_LSPACE_DIMENSION = prove
 (`!k l (h:A->B) d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        curve_genus (k,l) h = 0 /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> (&0 <= curve_divisor_degree (k,l) h d
             ==> &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) =
                 curve_divisor_degree (k,l) h d + &1) /\
            (curve_divisor_degree (k,l) h d < &0
             ==> curve_lspace (k,l) h d = {ring_0 l})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_over]) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_RR_GENUS_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`; `0`;
      `d:(B->bool)frag`] CURVE_RR_HYPOTHESIS_ELL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= curve_divisor_degree (k,l) (h:A->B) d` THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC CURVE_LSPACE_EQ_0 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The class of the divisor 0 and the inverse of a class in Pic0.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_COSET_0 = prove
 (`!k l (h:A->B).
        field l
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) frag_0 =
            group_id (curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `frag_0:(B->bool)frag`]
    CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0; FREE_ABELIAN_GROUP; IN_ELIM_THM;
                  FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP]);;

let CURVE_PIC0_COSET_INV = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_inv (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_neg d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`] QUOTIENT_GROUP_INV) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               RIGHT_COSET_SUBGROUP_GENERATED;
               CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED));
               CONJUNCT1(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two elements of a free abelian group.                   *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_FRAG_SUB = prove
 (`!(s:A->bool) x y.
        x IN group_carrier(free_abelian_group s) /\
        y IN group_carrier(free_abelian_group s)
        ==> frag_sub x y IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (x:A frag) UNION frag_support y` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The image of a finite sum of places under an automorphism of the          *)
(* function field.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_IMAGE_ITERATE = prove
 (`!(sg:B->B) (pl:K->B->bool) u.
        FINITE u
        ==> frag_extend (frag_of o IMAGE sg)
              (iterate frag_add u (\j. frag_of (pl j))) =
            iterate frag_add u (\j. frag_of (IMAGE sg (pl j)))`,
  SIMP_TAC[FRAG_EXTEND_SUM] THEN REWRITE_TAC[o_DEF; FRAG_EXTEND_OF]);;

(* ------------------------------------------------------------------------- *)
(* Absolute values compared through the unit ball v: |c| <= |a| iff c = 0    *)
(* when a = 0, and c / a in v otherwise.                                     *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_LE_UNIT_BALL = prove
 (`!k (abv:A->real) v c a.
        field k /\ absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        c IN ring_carrier k /\ a IN ring_carrier k
        ==> (abv c <= abv a <=>
             if a = ring_0 k then c = ring_0 k else ring_div k c a IN v)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `c:A`] ABSOLUTE_VALUE_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `c:A`] ABSOLUTE_VALUE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `ring_div k (c:A) a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV] THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `a:A`]
      ABSOLUTE_VALUE_POS_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the points pl j of an injective finite family is 1 at these    *)
(* points and 0 elsewhere.                                                   *)
(* ------------------------------------------------------------------------- *)

let DEST_FRAG_ITERATE_FRAG_OF_INJECTIVE = prove
 (`!(pl:K->A) u a.
        FINITE u /\ (!i j. i IN u /\ j IN u /\ pl i = pl j ==> i = j)
        ==> dest_frag (iterate frag_add u (\j. frag_of (pl j))) a =
            if a IN IMAGE pl u then &1 else &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`pl:K->A`; `frag_of:A->A frag`; `u:K->bool`]
   (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD)) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF THEN ASM_SIMP_TAC[FINITE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the disc clause of a chart says that every place off the nodes *)
(* has a disc coordinate; the fibre; the places of a fibre in a coordinate.  *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_DISCS_COORDINATE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm.
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) <=>
        !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
            ~(y IN nodes)
            ==> ?z. component_chart_coordinate (k,l) h v fb (w,r) (dom,pm)
                      y z`,
  REWRITE_TAC[component_chart_discs; component_chart_coordinate]);;

let COMPONENT_CHART_COORDINATE_POINT = prove
 (`!k l (h:A->B) v (fb:C ring) w r dom pm y z.
        component_chart_coordinate (k,l) h v fb (w,r) (dom,pm) y z
        ==> (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                 ==> curve_chart_point (k,l) h (dom,pm) y z c IN dom /\
                     pm (curve_chart_point (k,l) h (dom,pm) y z c) = y /\
                     curve_eval (k,l) h
                       (curve_chart_point (k,l) h (dom,pm) y z c) z = c) /\
            (!P. P IN dom /\ pm P = y
                 ==> curve_chart_point (k,l) h (dom,pm) y z
                       (curve_eval (k,l) h P z) = P) /\
            (!P Q. P IN dom /\ pm P = y /\ Q IN dom /\ pm Q = y /\
                   curve_eval (k,l) h P z = curve_eval (k,l) h Q z
                   ==> P = Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_coordinate] THEN
  INTRO_TAC "zw rz oz val uni" THEN
  SUBGOAL_THEN
   `!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
        ==> curve_chart_point (k,l) (h:A->B) (dom,pm) (y:C->bool) z c
            IN dom /\
            pm (curve_chart_point (k,l) h (dom,pm) y z c) = y /\
            curve_eval (k,l) h
              (curve_chart_point (k,l) h (dom,pm) y z c) z = c`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[curve_chart_point] THEN
    REMOVE_THEN "uni" (fun th ->
      MP_TAC((SPEC `c:A`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "uni" th) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(ACCEPT_TAC o SELECT_RULE o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y /\
          Q IN dom /\ pm Q = y /\
          curve_eval (k,l) (h:A->B) P z = curve_eval (k,l) h Q z
          ==> P = Q`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "val" (fun th ->
      MP_TAC((SPEC `Q:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "val" th) THEN
    DISCH_THEN(fun th ->
      USE_THEN "uni" (MP_TAC o C MATCH_MP (CONJUNCT2 th))) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "val" (fun th ->
      MP_TAC((SPEC `P:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "val" th) THEN
  DISCH_THEN(fun th ->
    USE_THEN "pt" (MP_TAC o C MATCH_MP (CONJUNCT2 th))) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE DISC LEMMA. A function z, integral on a chart, whose residue has      *)
(* order 1 at a place y off the nodes and which is regular on the whole      *)
(* fibre of y, is a disc coordinate at y: by the pointwise law its values    *)
(* on the fibre lie in the maximal ideal of v, and for c in that ideal the   *)
(* function z - c has the residue of z and no pole on the fibre, so by the   *)
(* degree law it has exactly one zero there, a simple one.                   *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_COORDINATE_REGULAR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y z.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        curve_place_degree (subfield_generated fb (IMAGE s v),fb) I y = 1 /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y ==> z IN P)
        ==> component_chart_coordinate (k,l) h v fb (w,r) (dom,pm) y z`,
  INTRO_TAC "!k l h v fb s w r dom nodes pm y z;
             fe vs ch pd deg feb yp yd yn zw oz fib" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`] COMPONENT_CHART_IMP) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "rp dpl c3 c4 c5 c6" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vk s1 s2 sz" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "m1 m2 hv" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_HOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "wl w0 w1 r0 r1 ad sb pw" THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` (LABEL_TAC "rz") THENL
   [DISCH_TAC THEN REMOVE_THEN "oz" MP_TAC THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y
        ==> z IN P /\ curve_place (k,l) (h:A->B) P /\
            curve_eval (k,l) h P z IN v /\
            (s:A->C) (curve_eval (k,l) h P z) = ring_0 fb`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:B) IN P` ASSUME_TAC THENL
     [USE_THEN "fib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = curve_eval (k,l) (h:A->B) P z` THEN
    REMOVE_THEN "ch" (fun th ->
      MP_TAC((SPEC `P:B->bool` o el 6 o CONJUNCTS o
              GEN_REWRITE_RULE I [component_chart]) th) THEN
      ASM_SIMP_TAC[] THEN LABEL_TAC "ch" th) THEN
    DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
    INTRO_TAC "ry ev near" THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(s:A->C) a IN ring_carrier (subfield_generated fb (IMAGE s v))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->C) a = r z \/
      ~(ring_inv fb (ring_sub fb (s a) ((r:B->C) z)) IN y)`
    ASSUME_TAC THENL
     [USE_THEN "near" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) z`; `(s:A->C) a`] CURVE_EVAL_OF_NEAR) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) z`] CURVE_EVAL_EQ_0) THEN
    ASM_REWRITE_TAC[INT_LE_REFL; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[component_chart_coordinate] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "val" (MP_TAC o C MATCH_MP (ASSUME
     `P IN dom /\ (pm:(B->bool)->(C->bool)) P = y`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sz" (fun th ->
      MP_TAC((SPEC `curve_eval (k,l) (h:A->B) P z`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "sz" th);
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN INTRO_TAC "cv cm" THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (s:A->C) c = ring_0 fb /\
    (h:A->B) c IN w /\ (r:B->C)(h c) = ring_0 fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) c) IN w /\ (r:B->C)(ring_sub l z (h c)) = r z`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l z ((h:A->B) c) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `r:B->C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = (h:A->B) c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) c`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `ring_sub l z ((h:A->B) c)`; `y:C->bool`]
   COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. curve_ord l P (ring_sub l z ((h:A->B) c))`;
    `{P | P IN dom /\ (pm:(B->bool)->(C->bool)) P = y /\
          ~(curve_ord l P (ring_sub l z ((h:A->B) c)) = &0)}`]
   ISUM_NONNEG_EQ_1) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "val" (fun th ->
      MP_TAC((SPEC `P:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "val" th) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_sub l z ((h:A->B) c)`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` MP_TAC) THEN
  INTRO_TAC "(qd qy qn) q1 qo" THEN
  SUBGOAL_THEN
   `!P. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y
        ==> (curve_eval (k,l) (h:A->B) P z = c <=> P = Q)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "val" (fun th ->
      MP_TAC((SPEC `P:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "val" th) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
                   `c:A`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `P:B->bool = Q` THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "qo" (fun th ->
      MP_TAC((SPEC `P:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "qo" th) THEN
      UNDISCH_TAC `&0 < curve_ord l P (ring_sub l z ((h:A->B) c))` THEN
      INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "key" (fun th ->
      MP_TAC((SPEC `Q:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "key" th);
    MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
    REMOVE_THEN "key" (fun th ->
      MP_TAC(SPEC `P1:B->bool` th) THEN MP_TAC(SPEC `P2:B->bool` th) THEN
      ASM_REWRITE_TAC[]) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a finite sum of divisors on a chart.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_ITERATE = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool))
    (f:K->(B->bool)frag) u.
        FINITE u
        ==> curve_chart_reduction (dom,pm) (iterate frag_add u f) =
            iterate frag_add u (\i. curve_chart_reduction (dom,pm) (f i))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`u:K->bool`,`u:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD;
           CURVE_CHART_REDUCTION_0; CURVE_CHART_REDUCTION_ADD]);;

(* ========================================================================= *)
(* 1. FIBRE DIVISORS OF A COVERING.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The sum of one place pl j of each fibre over distinct places ys j off     *)
(* the nodes of the first chart: a good effective divisor of degree t, 1 at  *)
(* the places pl j and 0 elsewhere, with the reductions sum ys and 0.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_DIVISOR_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys pl.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!i j. i < t /\ j < t /\ ys i = ys j ==> i = j) /\
     (!j. j < t ==> pl j IN dom1 /\ pm1 (pl j) = ys j)
     ==> iterate frag_add {j | j < t} (\j. frag_of (pl j)) IN
         group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
         (!P. dest_frag (iterate frag_add {j | j < t} (\j. frag_of (pl j)))
                P =
              if P IN IMAGE pl {j | j < t} then &1 else &0) /\
         curve_cover_good_divisor (dom1,dom2)
           (iterate frag_add {j | j < t} (\j. frag_of (pl j))) /\
         curve_chart_reduction (dom1,pm1)
           (iterate frag_add {j | j < t} (\j. frag_of (pl j))) =
         iterate frag_add (IMAGE ys {j | j < t}) frag_of /\
         curve_chart_reduction (dom2,pm2)
           (iterate frag_add {j | j < t} (\j. frag_of (pl j))) = frag_0 /\
         curve_divisor_degree (k,l) h
           (iterate frag_add {j | j < t} (\j. frag_of (pl j))) = &t`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inj fib" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "deg" (el 4 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1) in
    LABEL_TAC "dp1" (el 1 i1)) THEN
  USE_THEN "cov" (LABEL_TAC "plc" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  SUBGOAL_THEN `!P:B->bool. P IN dom1 ==> ~(P IN dom2)` (LABEL_TAC "dj")
  THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "dp1" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN dom1`)) THEN
    REMOVE_THEN "plc" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < t /\ j < t /\ (pl:num->B->bool) i = pl j ==> i = j`
  (LABEL_TAC "pinj") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "fib" (fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `j:num` th) THEN
      ASM_REWRITE_TAC[]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. dest_frag (iterate frag_add {j | j < t}
                    (\j. frag_of ((pl:num->B->bool) j))) P =
        if P IN IMAGE pl {j | j < t} then &1 else &0`
  (LABEL_TAC "df") THENL
   [GEN_TAC THEN MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF_INJECTIVE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    USE_THEN "pinj" ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "dp1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[curve_cover_good_divisor; SUBSET; frag_support;
                IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `P:B->bool` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN TRY(DISCH_THEN(K ALL_TAC)) THEN
    DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    SIMP_TAC[CURVE_CHART_REDUCTION_ITERATE; FINITE_NUMSEG_LT;
             CURVE_CHART_REDUCTION_OF] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `iterate frag_add {j | j < t} (\j. frag_of ((ys:num->C->bool) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`ys:num->C->bool`; `frag_of:(C->bool)->(C->bool)frag`;
        `{j:num | j < t}`]
       (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD)) THEN
      REWRITE_TAC[IN_ELIM_THM; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "inj" ACCEPT_TAC];
    MATCH_MP_TAC CURVE_CHART_REDUCTION_OFF_DOM THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    TRY(DISCH_THEN(K ALL_TAC)) THEN
    USE_THEN "dj" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `pl:num->B->bool`; `{j:num | j < t}`]
     CURVE_DIVISOR_DEGREE_ITERATE_POINTS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "deg" MATCH_MP_TAC THEN
    USE_THEN "dp1" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 2. K0: THE GOOD CLASSES WITH TRIVIAL SPECIALIZATION.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The class of an admissible divisor d lies in K0 iff the gluing datum of   *)
(* d is glued principal; K0 is the set of these classes.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> (right_coset
                   (free_abelian_group {w | curve_place (k,l) h w})
                   (curve_principal_divisors (k,l) h INTER
                    {c | curve_divisor_degree (k,l) h c = &0}) d IN
                  curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) <=>
                  curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) d IN
                  curve_glued_principal
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN INTRO_TAC "adm" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 8 ths)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_NODES_PLACES) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE
     [curve_glued_admissible; IN_ELIM_THM]
     (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) a))) THEN
    ASSUME_TAC(MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) a))) THEN
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_cover_k0; IN_ELIM_THM] THEN
  USE_THEN "adm" (fun a ->
    REWRITE_TAC[MATCH_MP CURVE_COVER_GOOD_CLASS_ADMISSIBLE a]) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_SP th) a])) THEN
  REWRITE_TAC[curve_glued_pic0] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; cgp_principal_admissible_subgroup] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_INTER]);;

let IN_CURVE_COVER_K0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) <=>
             ?d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
                 curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) d IN
                 curve_glued_principal
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt)) /\
                 x = right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0}) d`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[curve_cover_k0; IN_ELIM_THM]) THEN
    REWRITE_TAC[curve_cover_good_class] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "adm") SUBST_ALL_TAC)) THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      MP_TAC(MATCH_MP (MATCH_MP CURVE_COVER_K0_ADMISSIBLE th) a))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "adm")
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      ASM_REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_K0_ADMISSIBLE th) a]))]);;

(* ------------------------------------------------------------------------- *)
(* K0 is a subgroup of Pic0.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt)) subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (LABEL_TAC "k0" o MATCH_MP IN_CURVE_COVER_K0) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 8 ths]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_NODES_PLACES) THEN
  SUBGOAL_THEN
   `curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_cover_nodes m (xs,xt)) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
      (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "psub") THENL
   [MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2) d
        ==> d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
            curve_divisor_degree (k,l) h d = &0`
  (LABEL_TAC "admf") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "cov" (fun th -> MATCH_MP_TAC
       (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
      FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        REWRITE_RULE[curve_cover_admissible]);
      USE_THEN "cov" (fun th -> FIRST_X_ASSUM(fun a ->
        ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th a))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d d'. curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1)
             (dom2,pm2) d /\
           curve_cover_glue fb (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)) d IN
           curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt)) /\
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d' /\
           curve_cover_glue fb (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)) d' IN
           curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt))
           ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                 (frag_sub d d':(B->bool)frag) /\
               curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) (frag_sub d d') IN
               curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_SUB THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`fb:C ring`; `s:A->C`; `v:A->bool`; `dom1:(B->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `dom2:(B->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`;
        `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))`;
        `d:(B->bool)frag`; `d':(B->bool)frag`] CURVE_COVER_GLUE_SUB) THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
      (frag_0:(B->bool)frag) /\
    curve_cover_glue fb (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) (frag_0:(B->bool)frag) IN
    curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
      (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "zero") THENL
   [REWRITE_TAC[CURVE_COVER_ADMISSIBLE_0] THEN
    USE_THEN "psub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[curve_cover_glue; CURVE_CHART_REDUCTION_0; cgp_gluing_ops;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  USE_THEN "k0" (fun th -> REWRITE_TAC[subgroup_of; SUBSET; th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `frag_0:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_COSET_0 THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(B->bool)frag->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "ad")
       (CONJUNCTS_THEN2 (LABEL_TAC "gd") SUBST1_TAC))) THEN
    EXISTS_TAC `frag_sub frag_0 (d:(B->bool)frag)` THEN
    REMOVE_THEN "sub" (fun th ->
      MP_TAC((SPECL [`frag_0:(B->bool)frag`; `d:(B->bool)frag`]) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "sub" th) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 (d:A frag) = frag_neg d`] THEN
    MATCH_MP_TAC CURVE_PIC0_COSET_INV THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "ad")
         (CONJUNCTS_THEN2 (LABEL_TAC "gd") SUBST1_TAC)))
     (X_CHOOSE_THEN `d':(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "ae")
         (CONJUNCTS_THEN2 (LABEL_TAC "ge") SUBST1_TAC)))) THEN
    EXISTS_TAC `frag_sub d (frag_sub frag_0 (d':(B->bool)frag))` THEN
    REMOVE_THEN "sub" (fun th ->
      MP_TAC((SPECL [`frag_0:(B->bool)frag`; `d':(B->bool)frag`]) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "sub" th) THEN STRIP_TAC THEN
    REMOVE_THEN "sub" (fun th ->
      MP_TAC((SPECL [`d:(B->bool)frag`;
                     `frag_sub frag_0 (d':(B->bool)frag)`]) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "sub" th) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (d:A frag) (frag_sub frag_0 d') = frag_add d d'`] THEN
    MATCH_MP_TAC CURVE_PIC0_MUL THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 3. THE RESIDUE CURVE OF GENUS 0; GENERAL POSITION.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the residue curve has genus 0 and the covering has t + 1 nodes, then   *)
(* the curve has genus t; for t = 0 its Pic0 is trivial.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENUS_ZERO_GENUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     t + 1 = m
     ==> curve_genus (k,l) h = t /\
         (t = 0 ==> trivial_group (curve_pic0 (k,l) h))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 tm" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_GENUS) THEN
  USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tm" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `curve_genus (k,l) (h:A->B) = t` ASSUME_TAC THENL
     [MP_TAC th THEN ARITH_TAC; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_TRIVIAL_GENUS_ZERO THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function on the residue curve without poles is a constant: it lies in   *)
(* the image of the residue map of v, and its value at every place is the    *)
(* function itself.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_CONSTANT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. x IN ring_carrier fb /\
             (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                  ==> &0 <= curve_ord fb y x)
             ==> x IN IMAGE s v /\
                 !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                     ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                           I y x = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "feb" (el 8 ths) THEN LABEL_TAC "acb" (el 9 ths) THEN
    LABEL_TAC "kbc" (el 10 ths)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  X_GEN_TAC `x:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:C) IN IMAGE (s:A->C) v` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
     CURVE_RR_GENUS_ALGCLOSED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `x:C`] CURVE_EVAL_CONST) THEN
  ASM_REWRITE_TAC[I_THM]);;

(* ------------------------------------------------------------------------- *)
(* Fewer places than nodes are in general position (with no place on the     *)
(* second chart): a function on the residue curve with at most simple poles  *)
(* at the places of u, no other pole and a zero at every node of the first   *)
(* chart lies in L(sum u - sum nodes), a space of negative degree; and a     *)
(* function without poles is a constant. No hypothesis on the genus.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENERAL_POSITION_EMPTY = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     FINITE u /\ CARD u < m /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN nodes1))
     ==> curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
           (u,{})`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov fu cu up" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "feb" (el 8 ths) THEN LABEL_TAC "acb" (el 9 ths) THEN
    LABEL_TAC "kbc" (el 10 ths) THEN LABEL_TAC "pdb" (el 11 ths) THEN
    LABEL_TAC "degb" (el 12 ths)) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1" (el 1 ths)) THEN
  USE_THEN "cov" (LABEL_TAC "card" o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_CARD) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1) in
    LABEL_TAC "fn" (el 2 i1) THEN LABEL_TAC "np" (el 3 i1)) THEN
  REWRITE_TAC[curve_cover_general_position; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  USE_THEN "fu" (fun a -> USE_THEN "up" (fun b -> REWRITE_TAC[a; b])) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MP_TAC(SPEC `x:C`
     (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th))) THEN
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `x:C` THEN INTRO_TAC "xc x1 x2 x3" THEN
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (iterate frag_add u frag_of) = &(CARD u) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (iterate frag_add nodes1 frag_of) = &m`
  (CONJUNCTS_THEN2 (LABEL_TAC "du") (LABEL_TAC "dn")) THENL
   [USE_THEN "card" (SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    USE_THEN "degb" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `frag_sub (iterate frag_add u frag_of)
              (iterate frag_add nodes1 (frag_of:(C->bool)->(C->bool)frag))`]
   CURVE_LSPACE_EQ_0) THEN
  ANTS_TAC THENL
   [USE_THEN "feb" (fun a -> USE_THEN "pdb" (fun b -> REWRITE_TAC[a; b])) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `frag_support (iterate frag_add u (frag_of:(C->bool)->(C->bool)frag))
        UNION frag_support (iterate frag_add nodes1 frag_of)` THEN
      REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`{w | curve_place
                 (subfield_generated fb (IMAGE (s:A->C) v),fb) I w}`;
          `u:(C->bool)->bool`] ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP);
        MP_TAC(ISPECL
         [`{w | curve_place
                 (subfield_generated fb (IMAGE (s:A->C) v),fb) I w}`;
          `nodes1:(C->bool)->bool`]
         ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP)] THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      USE_THEN "du" (fun a -> USE_THEN "dn" (fun b ->
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; a; b])) THEN
      USE_THEN "cu" MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C` o MATCH_MP
   (SET_RULE `s = {a} ==> !x:C. x IN s ==> x = a`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN DISJ2_TAC THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DEST_FRAG_SUB; DEST_FRAG_ITERATE_FRAG_OF] THEN
  ASM_CASES_TAC `(w:C->bool) IN nodes1` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~((w:C->bool) IN u)` ASSUME_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "up" (fun th ->
      MP_TAC((SPEC `w:C->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "up" th);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "n1" (fun th ->
      MP_TAC((SPEC `w:C->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "n1" th) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REMOVE_THEN "x3" (fun th ->
      MP_TAC((SPEC `e:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "x3" th) THEN
    INT_ARITH_TAC;
    ASM_CASES_TAC `(w:C->bool) IN u` THEN ASM_REWRITE_TAC[] THENL
     [REMOVE_THEN "x2" (fun th ->
      MP_TAC((SPEC `w:C->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "x2" th) THEN
      INT_ARITH_TAC;
      REMOVE_THEN "x1" (fun th ->
      MP_TAC((SPEC `w:C->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "x1" th) THEN
      INT_ARITH_TAC]]);;

(* ========================================================================= *)
(* 4. THE COORDINATE DATUM: FIBRES, THE BASE DIVISOR, FIBRE DIVISORS.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The fibres of a coordinate datum in their coordinates: the place with a   *)
(* given value exists, the values lie in the maximal ideal, and a place of   *)
(* the fibre is determined by its value.                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATES_POINT = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 dom1 nodes1 pm1 m t ys ts.
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> (!j c. j < t /\ c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                ==> curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j) c
                    IN dom1 /\
                    pm1 (curve_chart_point (k,l) h (dom1,pm1)
                           (ys j) (ts j) c) = ys j /\
                    curve_eval (k,l) h
                      (curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j) c)
                      (ts j) = c) /\
         (!j P. j < t /\ P IN dom1 /\ pm1 P = ys j
                ==> ts j IN P /\ curve_eval (k,l) h P (ts j) IN v /\
                    (curve_eval (k,l) h P (ts j) = ring_0 k \/
                     ~(ring_inv k (curve_eval (k,l) h P (ts j)) IN v)) /\
                    curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j)
                      (curve_eval (k,l) h P (ts j)) = P) /\
         (!j P Q. j < t /\ P IN dom1 /\ pm1 P = ys j /\
                  Q IN dom1 /\ pm1 Q = ys j /\
                  curve_eval (k,l) h P (ts j) = curve_eval (k,l) h Q (ts j)
                  ==> P = Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_coordinates] THEN
  INTRO_TAC "tm inj dat" THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `c:A`] THEN INTRO_TAC "jt cm" THEN
    USE_THEN "jt" (fun a -> USE_THEN "dat" (fun th ->
      MP_TAC(MATCH_MP COMPONENT_CHART_COORDINATE_POINT
       (CONJUNCT2(CONJUNCT2(MATCH_MP th a)))))) THEN
    DISCH_THEN(MP_TAC o SPEC `c:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`] THEN INTRO_TAC "jt pf" THEN
    USE_THEN "jt" (fun a -> USE_THEN "dat" (fun th ->
      MP_TAC(MATCH_MP COMPONENT_CHART_COORDINATE_POINT
       (CONJUNCT2(CONJUNCT2(MATCH_MP th a)))) THEN
      MP_TAC(el 3 (CONJUNCTS(REWRITE_RULE[component_chart_coordinate]
       (CONJUNCT2(CONJUNCT2(MATCH_MP th a)))))))) THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    INTRO_TAC "tp ev dj" THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`; `Q:B->bool`] THEN
    INTRO_TAC "jt pq" THEN
    USE_THEN "jt" (fun a -> USE_THEN "dat" (fun th ->
      MP_TAC(MATCH_MP COMPONENT_CHART_COORDINATE_POINT
       (CONJUNCT2(CONJUNCT2(MATCH_MP th a)))))) THEN
    DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The places ys j (j < t) of a coordinate datum are in general position,    *)
(* with no place on the second chart.                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATES_GENERAL_POSITION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
           (IMAGE ys {j | j < t},{}) /\
         FINITE (IMAGE ys {j | j < t}) /\
         CARD (IMAGE ys {j | j < t}) = t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_coordinates] THEN
  INTRO_TAC "cov tm inj dat" THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (ys:num->C->bool) {j | j < t}) /\
    CARD (IMAGE (ys:num->C->bool) {j | j < t}) = t`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MP_TAC(ISPECL [`ys:num->C->bool`; `{j:num | j < t}`] CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_GENERAL_POSITION_EMPTY) th)) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [USE_THEN "tm" (SUBST1_TAC o SYM) THEN ARITH_TAC; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fibre divisors of a coordinate datum: good, effective, of degree t, with  *)
(* the reductions sum ys and 0. The divisor with given coordinate values in  *)
(* the maximal ideal is one, in particular the base divisor; and every       *)
(* fibre divisor is the divisor of its coordinate values.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> d IN group_carrier
               (free_abelian_group {P | curve_place (k,l) h P}) /\
         (!P. &0 <= dest_frag d P) /\
         curve_cover_good_divisor (dom1,dom2) d /\
         curve_chart_reduction (dom1,pm1) d =
         iterate frag_add (IMAGE ys {j | j < t}) frag_of /\
         curve_chart_reduction (dom2,pm2) d = frag_0 /\
         curve_divisor_degree (k,l) h d = &t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_coordinates; curve_cover_fibre_divisor] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "tm") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "dat")))
   (X_CHOOSE_THEN `pl:num->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "fib") SUBST1_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `pl:num->B->bool`] CURVE_COVER_FIBRE_DIVISOR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;

let CURVE_COVER_POINT_DIVISOR_FIBRE = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 dom1 nodes1 pm1 m t ys ts c.
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t ==> c j IN v /\ (c j = ring_0 k \/ ~(ring_inv k (c j) IN v)))
     ==> curve_cover_fibre_divisor (dom1,pm1) (t,ys)
           (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "dat cm" THEN
  REWRITE_TAC[curve_cover_fibre_divisor; curve_cover_point_divisor] THEN
  EXISTS_TAC
   `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
          ((ys:num->C->bool) j) (ts j) (c j)` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "dat" (MP_TAC o SPECL [`j:num`; `(c:num->A) j`] o CONJUNCT1 o
    MATCH_MP CURVE_COVER_COORDINATES_POINT) THEN
  REMOVE_THEN "cm" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "cm" th) THEN
  SIMP_TAC[]);;

let CURVE_COVER_BASE_DIVISOR_FIBRE = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 dom1 nodes1 pm1 m t ys ts.
     valuation_subring k v /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> curve_cover_fibre_divisor (dom1,pm1) (t,ys)
           (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_cover_base_divisor] THEN
  SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `m:num`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `\j:num. ring_0 (k:A ring)`]
   CURVE_COVER_POINT_DIVISOR_FIBRE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A fibre divisor minus the base divisor is admissible, its gluing datum    *)
(* is the identity (both reductions 0, the unit 1 at every node pair), and   *)
(* so its class lies in K0.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_DIVISOR_K0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
           (frag_sub d
             (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))) /\
         curve_cover_glue fb (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))
           (frag_sub d
             (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))) =
         group_id (curve_gluing_group
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt))) /\
         right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {c | curve_divisor_degree (k,l) h c = &0})
           (frag_sub d
             (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))) IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat fd" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    ASSUME_TAC(el 8 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "f0"
   (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE
     (CONJ (ASSUME `valuation_subring k (v:A->bool)`) th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fd" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))) THEN
    USE_THEN "f0" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))))) THEN
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
     (frag_sub d
       (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1) (t,ys,ts)))`
  (LABEL_TAC "adm") THENL
   [REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_SUB] THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) x = frag_0`;
                    CURVE_DIVISOR_DEGREE_0] THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_glue fb (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))
      (frag_sub d
        (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1) (t,ys,ts))) =
    group_id (curve_gluing_group
               (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               (curve_cover_nodes m (xs,xt)))`
  (LABEL_TAC "gl") THENL
   [REWRITE_TAC[curve_cover_glue; CURVE_CHART_REDUCTION_SUB; cgp_gluing_ops;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) x = frag_0`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_K0_ADMISSIBLE th) a])) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_ID THEN MATCH_MP_TAC cgp_principal_subgroup THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two chart domains of a covering are disjoint; a fibre divisor is the  *)
(* sum of the values of a lift of the places ys j (the form in which the     *)
(* torsion lemmas of the covering take a divisor of lifts).                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_DOMAINS_DISJOINT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !P. P IN dom1 ==> ~(P IN dom2)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1) in
    LABEL_TAC "dp1" (el 1 i1)) THEN
  USE_THEN "cov" (LABEL_TAC "plc" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "dp1" (ASSUME_TAC o C MATCH_MP
   (ASSUME `(P:B->bool) IN dom1`)) THEN
  REMOVE_THEN "plc" (MP_TAC o SPEC `P:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_COVER_FIBRE_DIVISOR_LIFT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> ?lf. (!y. y IN IMAGE ys {j | j < t}
                   ==> lf y IN dom1 /\ pm1 (lf y) = y) /\
              (!P. dest_frag d P =
                   if P IN IMAGE lf (IMAGE ys {j | j < t}) then &1 else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_coordinates; curve_cover_fibre_divisor] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "tm") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "dat")))
   (X_CHOOSE_THEN `pl:num->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "fib") SUBST1_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `pl:num->B->bool`] CURVE_COVER_FIBRE_DIVISOR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "df" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!j. j < t ==> (@i. i < t /\ (ys:num->C->bool) i = ys j) = j`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y. (pl:num->B->bool) (@i. i < t /\ (ys:num->C->bool) i = y)` THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    GEN_TAC THEN USE_THEN "df" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `IMAGE (\y. (pl:num->B->bool) (@i. i < t /\ (ys:num->C->bool) i = y))
            (IMAGE ys {j | j < t}) =
      IMAGE pl {j | j < t}`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* UNIQUENESS: two fibre divisors with a principal difference are equal.     *)
(* The function of the difference is normalized to the value 1 at a place    *)
(* of the first annulus; it is then the constant 1 (the first order          *)
(* argument of the covering for n = 1, with the places of the second         *)
(* divisor as the lifts).                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIBRE_DIVISOR_UNIQUE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d d'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d' /\
     frag_sub d d' IN curve_principal_divisors (k,l) h
     ==> d = d'`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat fd fe pr" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 7 ths]) THEN
  USE_THEN "cov" (LABEL_TAC "dj" o
    MATCH_MP CURVE_COVER_CHART_DOMAINS_DISJOINT) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_COORDINATES_GENERAL_POSITION (CONJ c a)) THEN
    USE_THEN "fd" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))) THEN
    USE_THEN "fe" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f))) THEN
      X_CHOOSE_THEN `lf:(C->bool)->(B->bool)`
       (CONJUNCTS_THEN2 (LABEL_TAC "lf1") (LABEL_TAC "lf2"))
       (MATCH_MP CURVE_COVER_FIBRE_DIVISOR_LIFT (CONJ c (CONJ a f)))))) THEN
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
     (frag_sub d (d':(B->bool)frag))`
  (LABEL_TAC "adm") THENL
   [REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_SUB] THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) x = frag_0`;
                    CURVE_DIVISOR_DEGREE_0] THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pr" (MP_TAC o CONJUNCT2 o REWRITE_RULE
   [curve_principal_divisors; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B` MP_TAC) THEN INTRO_TAC "gc gn gd" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_sub d (d':(B->bool)frag)`; `g0:B`]
   CURVE_COVER_NORMALIZED_FUNCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` (X_CHOOSE_THEN `R:B->bool` MP_TAC)) THEN
  REWRITE_TAC[DEST_FRAG_SUB] THEN
  INTRO_TAC "gw1 gw2 g0n og ra gr ev" THEN
  REMOVE_THEN "lf2" (fun lf2 ->
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`;
      `IMAGE (ys:num->C->bool) {j | j < t}`; `{}:(C->bool)->bool`;
      `lf:(C->bool)->(B->bool)`; `lf:(C->bool)->(B->bool)`;
      `d':(B->bool)frag`; `d:(B->bool)frag`; `1`; `gf:B`; `R:B->bool`]
     CURVE_COVER_FUNCTION_ONE) THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; IMAGE_CLAUSES; DEST_FRAG_ITERATE_FRAG_OF;
                 DEST_FRAG_0; RING_OF_NUM_1; FIELD_NONTRIVIAL;
                 INT_MUL_LID] THEN
    REWRITE_TAC[lf2] THEN ANTS_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C->bool`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      REMOVE_THEN "lf1" (fun th ->
      MP_TAC((SPEC `y:C->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "lf1" th) THEN
      DISCH_THEN(fun th ->
        USE_THEN "dj" (MP_TAC o C MATCH_MP (CONJUNCT1 th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `d':(B->bool)frag`] CURVE_DIVISOR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "og" (fun th ->
      MP_TAC((SPEC `w:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "og" th) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* EXISTENCE: over a residue curve of genus 0 every class of K0 is the class *)
(* of a fibre divisor minus the base divisor. The section of d + base (d an  *)
(* admissible divisor of the class) has a divisor de = div f + d + base that *)
(* is good, effective, with the reduction sum ys on the first chart off the  *)
(* nodes and 0 on the second: de has exactly one place, with multiplicity    *)
(* 1, on each fibre of the datum and none elsewhere.                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_FIBRE_DIVISOR_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> ?d. curve_cover_fibre_divisor (dom1,pm1) (t,ys) d /\
             x = right_coset
                  (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (frag_sub d
                    (curve_cover_base_divisor (k,l) h (dom1,pm1)
                       (t,ys,ts)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "dj" (MATCH_MP CURVE_COVER_CHART_DOMAINS_DISJOINT th) THEN
    LABEL_TAC "plc" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "gann"
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th) THEN
    (let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
     let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)
     and i2 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2) in
     LABEL_TAC "dp1" (el 1 i1) THEN LABEL_TAC "dp2" (el 1 i2) THEN
     LABEL_TAC "pp1" (el 4 i1) THEN LABEL_TAC "pp2" (el 4 i2) THEN
     LABEL_TAC "dn1" (el 5 i1) THEN LABEL_TAC "dn2" (el 5 i2))) THEN
  USE_THEN "dat" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_coordinates] th) in
    LABEL_TAC "tm" (el 0 ths) THEN LABEL_TAC "inj" (el 1 ths) THEN
    LABEL_TAC "dt" (el 2 ths)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "tm" (fun a ->
    LABEL_TAC "gl" (CONJUNCT1(MATCH_MP CURVE_COVER_GENUS_ZERO_GENUS
     (CONJ c (CONJ g a))))))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "f0"
   (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE
     (CONJ (ASSUME `valuation_subring k (v:A->bool)`) th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_COORDINATES_GENERAL_POSITION (CONJ c a)) THEN
    USE_THEN "f0" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))))) THEN
  USE_THEN "cov" (fun th -> USE_THEN "xk" (MP_TAC o
    REWRITE_RULE[MATCH_MP IN_CURVE_COVER_K0 th])) THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "adx")
     (CONJUNCTS_THEN2 (LABEL_TAC "gdx") SUBST1_TAC))) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adx" (fun a ->
    LABEL_TAC "ddx" (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th a)) THEN
    LABEL_TAC "cdx" (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS
      th) (CONJUNCT1(REWRITE_RULE[curve_cover_admissible] a))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `IMAGE (ys:num->C->bool) {j | j < t}`; `{}:(C->bool)->bool`;
    `dx:(B->bool)frag`;
    `curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
       (t,ys:num->C->bool,ts)`] CURVE_COVER_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD);
                    NEUTRAL_FRAG_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (X_CHOOSE_THEN `de:(B->bool)frag` MP_TAC)) THEN
  INTRO_TAC "fc f0n gde dep de0 fb1 fb2 dg1 dg2" THEN
  SUBGOAL_THEN
   `(!P. P IN dom1 ==> &0 <= dest_frag (de:(B->bool)frag) P) /\
    (!P. P IN dom2 ==> &0 <= dest_frag de P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "de0" MATCH_MP_TAC THENL
     [USE_THEN "dp1" MATCH_MP_TAC; USE_THEN "dp2" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN IMAGE (ys:num->C->bool) {j | j < t} <=> ?j. j < t /\ y = ys j`
  (LABEL_TAC "ymem") THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?pl. !j. j < t
             ==> pl j IN dom1 /\ (pm1:(B->bool)->(C->bool)) (pl j) = ys j /\
                 dest_frag (de:(B->bool)frag) (pl j) = &1 /\
                 !P. P IN dom1 /\ pm1 P = ys j /\ ~(P = pl j)
                     ==> dest_frag de P = &0`
  (X_CHOOSE_THEN `pl:num->B->bool` (LABEL_TAC "pl")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_CHART_REDUCTION_FIBRE_ONE THEN
    USE_THEN "n1" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "fb1" (fun fb1 -> REMOVE_THEN "dt" (fun dt ->
      MP_TAC(SPEC `(ys:num->C->bool) j` fb1) THEN
      MP_TAC(SPEC `j:num` dt) THEN ASM_REWRITE_TAC[])) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?i. i < t /\ (ys:num->C->bool) j = ys i`
     (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN IMAGE (pl:num->B->bool) {j | j < t} <=> ?j. j < t /\ P = pl j`
  (LABEL_TAC "pmem") THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag (de:(B->bool)frag) P =
            if ?j. j < t /\ P = (pl:num->B->bool) j then &1 else &0`
  (LABEL_TAC "dfe") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "plc" (fun th ->
      MP_TAC((SPEC `P:B->bool`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "plc" th) THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
     (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
     [COND_CASES_TAC THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC
       `?j. j < t /\ (pm1:(B->bool)->(C->bool)) P = (ys:num->C->bool) j`
      THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
        REMOVE_THEN "pl" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "pl" th) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
          GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `(pm1:(B->bool)->(C->bool)) P`]
       CURVE_CHART_REDUCTION_FIBRE_ZERO) THEN
      ANTS_TAC THENL
       [USE_THEN "n1" (fun th -> REWRITE_TAC[th]) THEN
        REMOVE_THEN "fb1" (fun fb1 ->
          MP_TAC(SPEC `(pm1:(B->bool)->(C->bool)) P` fb1) THEN
          ASM_SIMP_TAC[]);
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `~(?j. j < t /\ P = (pl:num->B->bool) j)`
       (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_THEN(X_CHOOSE_THEN `j:num`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
        REMOVE_THEN "pl" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "pl" th);
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `(pm2:(B->bool)->(C->bool)) P`]
       CURVE_CHART_REDUCTION_FIBRE_ZERO) THEN
      ANTS_TAC THENL
       [USE_THEN "n2" (fun th -> REWRITE_TAC[th]) THEN
        REMOVE_THEN "fb2" (fun th ->
      MP_TAC((SPEC `(pm2:(B->bool)->(C->bool)) P`) th) THEN
      ASM_SIMP_TAC[] THEN LABEL_TAC "fb2" th);
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `~(?j. j < t /\ P = (pl:num->B->bool) j)`
       (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_THEN(X_CHOOSE_THEN `j:num`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
        REMOVE_THEN "pl" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "pl" th);
        ALL_TAC] THEN
      USE_THEN "gann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_fibre_divisor (dom1,pm1) (t,ys:num->C->bool)
      (de:(B->bool)frag)`
  (LABEL_TAC "fde") THENL
   [REWRITE_TAC[curve_cover_fibre_divisor] THEN
    EXISTS_TAC `pl:num->B->bool` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
      `pl:num->B->bool`] CURVE_COVER_FIBRE_DIVISOR_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "fc2" (CONJUNCT1 th) THEN
      LABEL_TAC "fdf" (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `de:(B->bool)frag`;
      `iterate frag_add {j | j < t} (\j. frag_of ((pl:num->B->bool) j))`]
     CURVE_DIVISOR_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fde" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))))) THEN
  EXISTS_TAC `de:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dx:(B->bool)frag`;
    `frag_sub de
      (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
         (t,ys:num->C->bool,ts))`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL] THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_inv l (f:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
    USE_THEN "dep" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) w`)]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* 5. THE COORDINATES OF K0.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The fibre divisor of a class: for a fibre divisor d the class of          *)
(* d - base has the fibre divisor d; over a residue curve of genus 0 every   *)
(* class x of K0 is the class of (its fibre divisor) - base.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_DIVISOR_FIBRE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts)
           (right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0})
             (frag_sub d
               (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)))) =
         d`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat fd" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "f0"
   (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE
     (CONJ (ASSUME `valuation_subring k (v:A->bool)`) th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fd" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))) THEN
    USE_THEN "f0" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))))) THEN
  REWRITE_TAC[curve_cover_k0_divisor] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `d':(B->bool)frag` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [INTRO_TAC "fe eq" THEN CONV_TAC SYM_CONV THEN
    USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
      USE_THEN "fe" (fun f -> STRIP_ASSUME_TAC
       (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `frag_sub d
        (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts))`;
      `frag_sub d'
        (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts))`] CURVE_PIC0_COSET_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL] THEN
      CONJ_TAC THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (frag_sub (d:A frag) e) (frag_sub d' e) = frag_sub d d'`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `pv:A`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`;
      `adom:num->(B->bool)->bool`; `t1:num->B`; `t2:num->B`;
      `q:num->A`; `wd:num->num`; `xs:num->C->bool`;
      `xt:num->C->bool`; `t:num`; `ys:num->C->bool`; `ts:num->B`;
      `d:(B->bool)frag`; `d':(B->bool)frag`]
     CURVE_COVER_FIBRE_DIVISOR_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let CURVE_COVER_K0_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> curve_cover_fibre_divisor (dom1,pm1) (t,ys)
           (curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts) x) /\
         x = right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_sub
                 (curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts) x)
                 (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_K0_FIBRE_DIVISOR_EXISTS) THEN
  REWRITE_TAC[curve_cover_k0_divisor] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the class of a fibre divisor sum pl j - base: the      *)
(* values of the functions ts j at the places pl j.                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_COORDINATE_FIBRE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts pl.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t ==> pl j IN dom1 /\ pm1 (pl j) = ys j)
     ==> !j. j < t
             ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                  (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (frag_sub
                      (iterate frag_add {j | j < t} (\j. frag_of (pl j)))
                      (curve_cover_base_divisor (k,l) h (dom1,pm1)
                         (t,ys,ts)))) j =
                 curve_eval (k,l) h (pl j) (ts j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat fib" THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_cover_fibre_divisor (dom1,pm1) (t,ys:num->C->bool)
      (iterate frag_add {j | j < t} (\j. frag_of ((pl:num->B->bool) j)))`
  (LABEL_TAC "fd") THENL
   [REWRITE_TAC[curve_cover_fibre_divisor] THEN
    EXISTS_TAC `pl:num->B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_cover_k0_coordinate] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "fd" (fun f ->
    REWRITE_TAC[MATCH_MP CURVE_COVER_K0_DIVISOR_FIBRE
     (CONJ c (CONJ a f))]))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "inj"
   (el 1 (CONJUNCTS(REWRITE_RULE[curve_cover_coordinates] th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `pl:num->B->bool`] CURVE_COVER_FIBRE_DIVISOR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "df" o CONJUNCT1 o CONJUNCT2) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `P:B->bool` THEN
  USE_THEN "df" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
   [ASM_CASES_TAC `(P:B->bool) IN IMAGE pl {j | j < t}` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    STRIP_TAC THEN AP_TERM_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "fib" (fun th ->
      MP_TAC((SPEC `i:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "fib" th) THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(pl:num->B->bool) j IN IMAGE pl {j | j < t}`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE COORDINATES ARE A BIJECTION of K0 onto the t-tuples of elements of    *)
(* the maximal ideal of v (residue curve of genus 0): the coordinates of a   *)
(* class lie in the maximal ideal and its fibre divisor is the divisor of    *)
(* its coordinates; classes with the same coordinates are equal; every       *)
(* tuple is the tuple of coordinates of the class of its divisor - base.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_COORDINATES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j
                  IN v /\
                  (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     x j = ring_0 k \/
                   ~(ring_inv k
                      (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                         (t,ys,ts) x j) IN v))) /\
         curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts) x =
         curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts)
           (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "xk" (fun xk -> MP_TAC
     (MATCH_MP CURVE_COVER_K0_FIBRE_DIVISOR_EXISTS
       (CONJ c (CONJ g (CONJ a xk)))))))) THEN
  REWRITE_TAC[curve_cover_fibre_divisor] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `pl:num->B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fib") SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `curve_cover_fibre_divisor (dom1,pm1) (t,ys:num->C->bool)
      (iterate frag_add {j | j < t} (\j. frag_of ((pl:num->B->bool) j)))`
  (LABEL_TAC "fd") THENL
   [REWRITE_TAC[curve_cover_fibre_divisor] THEN
    EXISTS_TAC `pl:num->B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fd" (fun f -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_K0_DIVISOR_FIBRE (CONJ c (CONJ a f))]) THEN
    USE_THEN "fib" (fun f -> LABEL_TAC "co"
     (MATCH_MP CURVE_COVER_K0_COORDINATE_FIBRE (CONJ c (CONJ a f)))))) THEN
  USE_THEN "dat" (LABEL_TAC "pt" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP CURVE_COVER_COORDINATES_POINT) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "pt" (fun th ->
      MP_TAC((SPECL [`j:num`; `(pl:num->B->bool) j`]) th) THEN
      ASM_SIMP_TAC[] THEN LABEL_TAC "pt" th);
    REWRITE_TAC[curve_cover_point_divisor] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    REMOVE_THEN "pt" (fun th ->
      MP_TAC((SPECL [`j:num`; `(pl:num->B->bool) j`]) th) THEN
      ASM_SIMP_TAC[] THEN LABEL_TAC "pt" th)]);;

let CURVE_COVER_K0_COORDINATE_INJECTIVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts x y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     (!j. j < t
          ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j =
              curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) y j)
     ==> x = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat xk yk eq" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "xk" (fun xk ->
      MP_TAC(CONJUNCT2(MATCH_MP CURVE_COVER_K0_DIVISOR
       (CONJ c (CONJ g (CONJ a xk))))) THEN
      REWRITE_TAC[CONJUNCT2(MATCH_MP CURVE_COVER_K0_COORDINATES
       (CONJ c (CONJ g (CONJ a xk))))]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "yk" (fun yk ->
      MP_TAC(CONJUNCT2(MATCH_MP CURVE_COVER_K0_DIVISOR
       (CONJ c (CONJ g (CONJ a yk))))) THEN
      REWRITE_TAC[CONJUNCT2(MATCH_MP CURVE_COVER_K0_COORDINATES
       (CONJ c (CONJ g (CONJ a yk))))]) THEN
    DISCH_THEN SUBST1_TAC))) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[curve_cover_point_divisor] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let CURVE_COVER_K0_COORDINATE_SURJECTIVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts c.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     (!j. j < t ==> c j IN v /\ (c j = ring_0 k \/ ~(ring_inv k (c j) IN v)))
     ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0})
           (frag_sub
             (curve_cover_point_divisor (k,l) h (dom1,pm1) (t,ys,ts) c)
             (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))) IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt)) /\
         (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {e | curve_divisor_degree (k,l) h e = &0})
                     (frag_sub
                       (curve_cover_point_divisor (k,l) h (dom1,pm1)
                          (t,ys,ts) c)
                       (curve_cover_base_divisor (k,l) h (dom1,pm1)
                          (t,ys,ts)))) j = c j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat cm" THEN
  USE_THEN "dat" (fun a -> USE_THEN "cm" (fun c ->
    LABEL_TAC "fd" (MATCH_MP CURVE_COVER_POINT_DIVISOR_FIBRE (CONJ a c)))) THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
      USE_THEN "fd" (fun f -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2
       (MATCH_MP CURVE_COVER_FIBRE_DIVISOR_K0 (CONJ c (CONJ a f)))))))) ;
    ALL_TAC] THEN
  USE_THEN "dat" (LABEL_TAC "pt" o CONJUNCT1 o
    MATCH_MP CURVE_COVER_COORDINATES_POINT) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> curve_chart_point (k,l) (h:A->B) (dom1,pm1)
              ((ys:num->C->bool) j) (ts j) (c j) IN dom1 /\
            pm1 (curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j) (c j)) =
            ys j /\
            curve_eval (k,l) h
              (curve_chart_point (k,l) h (dom1,pm1) (ys j) (ts j) (c j))
              (ts j) = c j`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pt" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`;
    `\j. curve_chart_point (k,l) (h:A->B) (dom1,pm1)
           ((ys:num->C->bool) j) (ts j) ((c:num->A) j)`]
   CURVE_COVER_K0_COORDINATE_FIBRE) THEN
  ASM_SIMP_TAC[curve_cover_point_divisor]);;

let CURVE_COVER_K0_COORDINATE_BIJECTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> (!x j. x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\ j < t
                ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                      x j IN v /\
                    (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                       x j = ring_0 k \/
                     ~(ring_inv k
                        (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                           (t,ys,ts) x j) IN v))) /\
         (!x y. x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                (!j. j < t
                     ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                           (t,ys,ts) x j =
                         curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                           (t,ys,ts) y j)
                ==> x = y) /\
         (!c. (!j. j < t
                   ==> c j IN v /\
                       (c j = ring_0 k \/ ~(ring_inv k (c j) IN v)))
              ==> ?x. x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1)
                             (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
                      !j. j < t
                          ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                                (t,ys,ts) x j = c j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat" THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "xk jt" THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
      USE_THEN "xk" (fun xk -> USE_THEN "jt" (fun jt -> ACCEPT_TAC
       (MATCH_MP (CONJUNCT1(MATCH_MP CURVE_COVER_K0_COORDINATES
         (CONJ c (CONJ g (CONJ a xk))))) jt))))));
    REPEAT GEN_TAC THEN INTRO_TAC "xk yk eq" THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
      USE_THEN "xk" (fun xk -> USE_THEN "yk" (fun yk ->
        USE_THEN "eq" (fun e -> ACCEPT_TAC
         (MATCH_MP CURVE_COVER_K0_COORDINATE_INJECTIVE
           (CONJ c (CONJ g (CONJ a (CONJ xk (CONJ yk e))))))))))));
    X_GEN_TAC `c:num->A` THEN INTRO_TAC "cm" THEN
    USE_THEN "cov" (fun cv -> USE_THEN "dat" (fun a ->
      USE_THEN "cm" (fun cm -> MP_TAC
       (MATCH_MP CURVE_COVER_K0_COORDINATE_SURJECTIVE
         (CONJ cv (CONJ a cm)))))) THEN
    DISCH_THEN(fun th ->
      EXISTS_TAC (rand(rator(concl(CONJUNCT1 th)))) THEN ACCEPT_TAC th)]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the identity class are 0.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_COORDINATE_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> !j. j < t
             ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                   (group_id (curve_pic0 (k,l) h)) j = ring_0 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    MP_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP IN_SUBRING_0 o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `\j:num. ring_0 (k:A ring)`]
   CURVE_COVER_K0_COORDINATE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[GSYM curve_cover_base_divisor;
                  FRAG_MODULE `frag_sub (x:A frag) x = frag_0`] THEN
  ASM_SIMP_TAC[CURVE_PIC0_COSET_0]);;

(* ------------------------------------------------------------------------- *)
(* The radius of a class: the largest absolute value of its coordinates.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_RADIUS_LE = prove
 (`!k l (h:A->B) abv (dom1:(B->bool)->bool) (pm1:(B->bool)->(C->bool))
    t ys ts x a.
        curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x <= a <=>
        &0 <= a /\
        !j. j < t
            ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                       (t,ys,ts) x j) <= a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_k0_radius] THEN
  SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_INSERT; FINITE_IMAGE;
           FINITE_NUMSEG_LT; NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let CURVE_COVER_K0_RADIUS_LT = prove
 (`!k l (h:A->B) abv (dom1:(B->bool)->bool) (pm1:(B->bool)->(C->bool))
    t ys ts x a.
        curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x < a <=>
        &0 < a /\
        !j. j < t
            ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                       (t,ys,ts) x j) < a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_k0_radius] THEN
  SIMP_TAC[REAL_SUP_LT_FINITE; FINITE_INSERT; FINITE_IMAGE;
           FINITE_NUMSEG_LT; NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let CURVE_COVER_K0_RADIUS_BOUNDS = prove
 (`!k l (h:A->B) abv (dom1:(B->bool)->bool) (pm1:(B->bool)->(C->bool))
    t ys ts x.
        &0 <= curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x /\
        (!j. j < t
             ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                        (t,ys,ts) x j) <=
                 curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x) /\
        (curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x = &0 \/
         ?j. j < t /\
             curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x =
             abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                    (t,ys,ts) x j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM CURVE_COVER_K0_RADIUS_LE; REAL_LE_REFL; CONJ_ASSOC] THEN
  REWRITE_TAC[curve_cover_k0_radius] THEN
  MP_TAC(ISPEC
   `&0 INSERT
    IMAGE (\j. (abv:A->real) (curve_cover_k0_coordinate (k,l) (h:A->B)
                 ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool)))
                 (t,ys,ts) x j)) {j | j < t}` SUP_FINITE) THEN
  SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT;
           NOT_INSERT_EMPTY] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN SMT_TAC[]);;

(* ========================================================================= *)
(* 6. THE NORMAL FORM OF A FUNCTION WITH REDUCTIONS 0.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good principal divisor dg with both reductions 0 is the divisor of a    *)
(* function gf that is integral on both charts with both residues 1 and has  *)
(* the value 1 at a place R of the first annulus. (A scaling g1 of a         *)
(* function of dg is integral on both charts with nonzero residues of order  *)
(* 0 at the nodes; its residues have the divisors red_i dg = 0, so they are  *)
(* constants; they agree with the residue of the value of g1 at R by the     *)
(* laws of the node; divide g1 by that value, a unit of v.) No hypothesis    *)
(* on the genus and no coordinate datum.                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NORMAL_FORM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt dg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_good_divisor (dom1,dom2) dg /\
     curve_chart_reduction (dom1,pm1) dg = frag_0 /\
     curve_chart_reduction (dom2,pm2) dg = frag_0 /\
     dg IN curve_principal_divisors (k,l) h
     ==> ?gf R. gf IN w1 /\ gf IN w2 /\ ~(gf = ring_0 l) /\
                r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
                (!P. curve_place (k,l) h P
                     ==> curve_ord l P gf = dest_frag dg P) /\
                R IN adom 0 /\ gf IN R /\
                curve_eval (k,l) h R gf = ring_1 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gd rd1 rd2 pr" THEN
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
      (dg:(B->bool)frag)`
  (LABEL_TAC "adm") THENL
   [REWRITE_TAC[curve_cover_admissible] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0];
    ALL_TAC] THEN
  USE_THEN "pr" (MP_TAC o CONJUNCT2 o REWRITE_RULE
   [curve_principal_divisors; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B` MP_TAC) THEN INTRO_TAC "gc g00 dgp" THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL [`dg:(B->bool)frag`; `g0:B`]
    (MATCH_MP CURVE_COVER_ADMISSIBLE_PRINCIPAL_SCALING th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 gw1 n1 gw2 n2 nod" THEN
  ABBREV_TAC `g1 = ring_mul l ((h:A->B) c) g0` THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 4 ths; el 5 ths] THEN
    LABEL_TAC "ub" (el 6 ths)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 5 ths; el 6 ths; el 7 ths; el 8 ths] THEN
    LABEL_TAC "deg" (el 4 ths) THEN
    (let hs = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 ths))
     and hs2 = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 6 ths)) in
     LABEL_TAC "wl" (el 0 hs) THEN LABEL_TAC "rc1" (el 3 hs) THEN
     LABEL_TAC "r10" (el 4 hs) THEN LABEL_TAC "rc2" (el 3 hs2))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 0 ths)) THEN
  USE_THEN "cov" (fun th ->
    let p = MATCH_MP CURVE_COVER_NODES_PLACES th in
    MP_TAC(SPEC `((xs:num->C->bool) 0,(xt:num->C->bool) 0)`
     (CONJUNCT1 p))) THEN
  REWRITE_TAC[IN_CURVE_COVER_NODES] THEN ANTS_TAC THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ps") (LABEL_TAC "pt")) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  SUBGOAL_THEN `(g1:B) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P g1 = dest_frag dg P`
  (LABEL_TAC "og1") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "g1" THEN
    USE_THEN "dgp" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPEC `0` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) 0`; `(t1:num->B) 0`; `(q:num->A) 0`]
     CURVE_ANNULUS_TWO_DEPTHS) THEN
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:B->bool` (X_CHOOSE_THEN `R':B->bool`
   (ASSUME_TAC o CONJUNCT1))) THEN
  REMOVE_THEN "ub" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!P. P IN (adom:num->(B->bool)->bool) 0
        ==> curve_place (k,l) (h:A->B) P /\ curve_ord l P (g1:B) = &0`
  (LABEL_TAC "a0") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "anp" (MP_TAC o SPECL [`0`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "og1" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    REMOVE_THEN "gan" (MP_TAC o
      SPECL [`dg:(B->bool)frag`; `0`; `P:B->bool`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`0`; `g1:B`; `R:B->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_THEN(fun th ->
      USE_THEN "a0" (fun a -> REWRITE_TAC[MATCH_MP a th; INT_LE_REFL]));
    ALL_TAC] THEN
  ABBREV_TAC `bv = curve_eval (k,l) (h:A->B) R g1` THEN
  INTRO_TAC "bvv sb" THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPECL [`dg:(B->bool)frag`; `g1:B`]
    (MATCH_MP CURVE_COVER_RESIDUE_DIVISORS th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "og1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rd1" (fun a -> USE_THEN "rd2" (fun b ->
    REWRITE_TAC[a; b; DEST_FRAG_0])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o1" o GSYM)
                             (LABEL_TAC "o2" o GSYM)) THEN
  USE_THEN "cov" (fun th ->
    MP_TAC(SPEC `(r1:B->C) g1`
     (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_LE_REFL];
      DISCH_THEN(LABEL_TAC "e1" o CONJUNCT2)] THEN
    MP_TAC(SPEC `(r2:B->C) g1`
     (MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_LE_REFL];
      DISCH_THEN(LABEL_TAC "e2" o CONJUNCT2)]) THEN
  SUBGOAL_THEN `(r1:B->C) g1 = (s:A->C) bv` (LABEL_TAC "sb1") THENL
   [USE_THEN "sb" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "e1" MATCH_MP_TAC THEN USE_THEN "ps" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "sb" (K ALL_TAC) THEN
  SUBGOAL_THEN `(r2:B->C) g1 = (s:A->C) bv` (LABEL_TAC "sb2") THENL
   [USE_THEN "cov" (MP_TAC o SPECL [`0`; `g1:B`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_THEN(fun th ->
        USE_THEN "a0" (fun a -> REWRITE_TAC[MATCH_MP a th; INT_LE_REFL]));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "e1" (fun th -> USE_THEN "ps" (fun p ->
      REWRITE_TAC[MATCH_MP th p])) THEN
    USE_THEN "e2" (fun th -> USE_THEN "pt" (fun p ->
      REWRITE_TAC[MATCH_MP th p])) THEN
    USE_THEN "sb1" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> ACCEPT_TAC
     (TRANS (SYM(CONJUNCT2(CONJUNCT2 th))) (CONJUNCT1(CONJUNCT2 th))));
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A->C) bv = ring_0 fb)` ASSUME_TAC THENL
   [USE_THEN "sb1" (SUBST1_TAC o SYM) THEN USE_THEN "n1" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "s1" (el 1 ths) THEN LABEL_TAC "s2" (el 2 ths) THEN
    MP_TAC(SPEC `bv:A` (el 3 ths))) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(bv:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "bv" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `bv:A`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (bv:A) IN ring_carrier k /\ ~(ring_inv k bv = ring_0 k) /\
    ring_inv k bv IN v /\ ring_inv k (ring_inv k bv) IN v /\
    ring_mul k (ring_inv k bv) bv = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb ((s:A->C) (ring_inv k bv)) (s bv) = ring_1 fb`
  (LABEL_TAC "un") THENL
   [REMOVE_THEN "s2" (fun th ->
      MP_TAC((SPECL [`ring_inv k (bv:A)`; `bv:A`]) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "s2" th) THEN
    DISCH_THEN(fun th -> USE_THEN "s1" (fun s1 ->
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th)); s1]));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `g1:B`; `ring_inv k (bv:A)`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `g1:B`; `ring_inv k (bv:A)`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gf = ring_mul l ((h:A->B) (ring_inv k bv)) g1` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC [`gf:B`; `R:B->bool`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "a0" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(R:B->bool) IN (adom:num->(B->bool)->bool) 0`)) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r1:B->C) (ring_0 l) = ring_0 fb)` THEN
    USE_THEN "r10" (fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "gf" THEN
    USE_THEN "og1" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g1:B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(h:A->B) (ring_inv k bv) IN R` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
      `(h:A->B) (ring_inv k bv)`; `g1:B`] CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ring_inv k (bv:A)`]
     CURVE_EVAL_CONST) THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) R = 1` ASSUME_TAC THENL
     [USE_THEN "deg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 7. EQUIVARIANCE FOR ONE SEMILINEAR PAIR.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A semilinear pair (sg,tg) that fixes the coordinate functions and maps    *)
(* the fibres of the datum into themselves: on a fibre, the coordinate of    *)
(* the image place is tg of the coordinate; the base places and the base     *)
(* divisor are fixed; the image of a fibre divisor is a fibre divisor.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATE_AUTOMORPHISM_FIBRE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg)
     ==> (!j P. j < t /\ P IN dom1 /\ pm1 P = ys j
                ==> IMAGE sg P IN dom1 /\ pm1 (IMAGE sg P) = ys j /\
                    curve_eval (k,l) h (IMAGE sg P) (ts j) =
                    tg (curve_eval (k,l) h P (ts j))) /\
         (!j. j < t
              ==> IMAGE sg (curve_chart_point (k,l) h (dom1,pm1)
                              (ys j) (ts j) (ring_0 k)) =
                  curve_chart_point (k,l) h (dom1,pm1)
                    (ys j) (ts j) (ring_0 k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_coordinate_automorphism] THEN
  INTRO_TAC "cov dat (sa ta sl fx)" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "deg" (el 4 ths) THEN
    LABEL_TAC "wl" (el 0 (CONJUNCTS
     (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 5 ths)))) THEN
    LABEL_TAC "fe" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "vs" (el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    (let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
     LABEL_TAC "dp1" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))))) THEN
  USE_THEN "dat" (LABEL_TAC "dt" o el 2 o CONJUNCTS o
    REWRITE_RULE[curve_cover_coordinates]) THEN
  SUBGOAL_THEN
   `!j P. j < t /\ P IN dom1 /\ (pm1:(B->bool)->(C->bool)) P = ys j
          ==> IMAGE (sg:B->B) P IN dom1 /\ pm1 (IMAGE sg P) = ys j /\
              curve_eval (k,l) (h:A->B) (IMAGE sg P) (ts j) =
              (tg:A->A) (curve_eval (k,l) h P (ts j))`
  (LABEL_TAC "fib") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `P:B->bool`] THEN INTRO_TAC "jt pd py" THEN
    REMOVE_THEN "fx" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "fx" th) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st") (MP_TAC o SPEC `P:B->bool`))
    THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`; `P:B->bool`;
      `(ts:num->B) j`] CURVE_EVAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [USE_THEN "dp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN USE_THEN "wl" MATCH_MP_TAC THEN
    REMOVE_THEN "dt" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[component_chart_coordinate] THEN
      LABEL_TAC "dt" th) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_0 k IN (v:A->bool) /\ (tg:A->A) (ring_0 k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "vs" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [valuation_subring]) THEN
      SIMP_TAC[IN_SUBRING_0];
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism]];
    ALL_TAC] THEN
  USE_THEN "dat" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_COVER_COORDINATES_POINT) THEN
  ABBREV_TAC
   `Q = curve_chart_point (k,l) (h:A->B) (dom1,pm1)
          ((ys:num->C->bool) j) (ts j) (ring_0 k)` THEN
  SUBGOAL_THEN
   `(Q:B->bool) IN dom1 /\
    (pm1:(B->bool)->(C->bool)) Q = (ys:num->C->bool) j /\
    curve_eval (k,l) (h:A->B) Q ((ts:num->B) j) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
  REMOVE_THEN "fib" (fun th ->
      MP_TAC((SPECL [`j:num`; `Q:B->bool`]) th) THEN
      ASM_SIMP_TAC[] THEN LABEL_TAC "fib" th));;

let CURVE_COVER_COORDINATE_AUTOMORPHISM_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg)
     ==> frag_extend (frag_of o IMAGE sg)
           (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)) =
         curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts) /\
         (!d. curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
              ==> curve_cover_fibre_divisor (dom1,pm1) (t,ys)
                    (frag_extend (frag_of o IMAGE sg) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat aut" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "aut" (fun u ->
    CONJUNCTS_THEN2 (LABEL_TAC "af") (LABEL_TAC "aq")
     (MATCH_MP CURVE_COVER_COORDINATE_AUTOMORPHISM_FIBRE
       (CONJ c (CONJ a u)))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_base_divisor; curve_cover_point_divisor] THEN
    SIMP_TAC[CURVE_DIVISOR_IMAGE_ITERATE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN
    REWRITE_TAC[curve_cover_fibre_divisor] THEN
    DISCH_THEN(X_CHOOSE_THEN `pl:num->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "fib") SUBST1_TAC)) THEN
    EXISTS_TAC `\j. IMAGE (sg:B->B) ((pl:num->B->bool) j)` THEN
    SIMP_TAC[CURVE_DIVISOR_IMAGE_ITERATE; FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "fib" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "fib" th) THEN
    STRIP_TAC THEN
    REMOVE_THEN "af" (fun th ->
      MP_TAC((SPECL [`j:num`; `(pl:num->B->bool) j`]) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "af" th) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The class of a fibre divisor minus the base: its image under the pair is  *)
(* the class of the image divisor minus the base, again in K0, and its       *)
(* coordinates are the images under tg of the coordinates.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATE_AUTOMORPHISM_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg tg d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     curve_cover_fibre_divisor (dom1,pm1) (t,ys) d
     ==> IMAGE (frag_extend (frag_of o IMAGE sg))
          (right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {e | curve_divisor_degree (k,l) h e = &0})
            (frag_sub d
              (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)))) =
         right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0})
           (frag_sub (frag_extend (frag_of o IMAGE sg) d)
             (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat aut fd" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    ASSUME_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "f0"
   (MATCH_MP CURVE_COVER_BASE_DIVISOR_FIBRE
     (CONJ (ASSUME `valuation_subring k (v:A->bool)`) th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fd" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))) THEN
    USE_THEN "f0" (fun f -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_FIBRE_DIVISOR (CONJ c (CONJ a f)))) THEN
    USE_THEN "aut" (fun u -> LABEL_TAC "e0"
     (CONJUNCT1(MATCH_MP CURVE_COVER_COORDINATE_AUTOMORPHISM_DIVISOR
       (CONJ c (CONJ a u))))))) THEN
  USE_THEN "aut" (STRIP_ASSUME_TAC o
    REWRITE_RULE[curve_cover_coordinate_automorphism]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
    `frag_sub d
      (curve_cover_base_divisor (k,l) (h:A->B) (dom1,pm1)
         (t,ys:num->C->bool,ts))`] CURVE_PIC0_IMAGE_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL] THEN
    MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th; FRAG_EXTEND_SUB])]);;

(* ------------------------------------------------------------------------- *)
(* EQUIVARIANCE ON K0 (residue curve of genus 0): the pair maps K0 into K0,  *)
(* the fibre divisor of the image class is the image of the fibre divisor,   *)
(* and the coordinates of the image class are the images under tg of the     *)
(* coordinates.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_AUTOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg tg x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt)) /\
         curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts)
           (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
         frag_extend (frag_of o IMAGE sg)
           (curve_cover_k0_divisor (k,l) h (dom1,pm1) (t,ys,ts) x) /\
         (!j. j < t
              ==> curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) j =
                  tg (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                        (t,ys,ts) x j))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat aut xk" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "xk" (fun xk -> MP_TAC
     (MATCH_MP CURVE_COVER_K0_FIBRE_DIVISOR_EXISTS
       (CONJ c (CONJ g (CONJ a xk)))))))) THEN
  REWRITE_TAC[curve_cover_fibre_divisor] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `pl:num->B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fib") SUBST1_TAC)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "aut" (fun u ->
    LABEL_TAC "af" (CONJUNCT1
     (MATCH_MP CURVE_COVER_COORDINATE_AUTOMORPHISM_FIBRE
       (CONJ c (CONJ a u))))))) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> IMAGE (sg:B->B) (pl j) IN dom1 /\
            (pm1:(B->bool)->(C->bool)) (IMAGE sg (pl j)) = ys j /\
            curve_eval (k,l) (h:A->B) (IMAGE sg (pl j)) (ts j) =
            (tg:A->A) (curve_eval (k,l) h (pl j) (ts j))`
  (LABEL_TAC "fib2") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "af" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_fibre_divisor (dom1,pm1) (t,ys:num->C->bool)
      (iterate frag_add {j | j < t} (\j. frag_of ((pl:num->B->bool) j))) /\
    curve_cover_fibre_divisor (dom1,pm1) (t,ys)
      (iterate frag_add {j | j < t} (\j. frag_of (IMAGE (sg:B->B) (pl j))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fd") (LABEL_TAC "fd2")) THENL
   [REWRITE_TAC[curve_cover_fibre_divisor] THEN CONJ_TAC THENL
     [EXISTS_TAC `pl:num->B->bool` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `\j. IMAGE (sg:B->B) ((pl:num->B->bool) j)` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "aut" (fun u ->
    USE_THEN "fd" (fun f -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_COORDINATE_AUTOMORPHISM_CLASS
       (CONJ c (CONJ a (CONJ u f)))])))) THEN
  SIMP_TAC[CURVE_DIVISOR_IMAGE_ITERATE; FINITE_NUMSEG_LT] THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fd" (fun f -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_K0_DIVISOR_FIBRE (CONJ c (CONJ a f))]) THEN
    USE_THEN "fd2" (fun f -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_K0_DIVISOR_FIBRE (CONJ c (CONJ a f));
      CONJUNCT2(CONJUNCT2(MATCH_MP CURVE_COVER_FIBRE_DIVISOR_K0
       (CONJ c (CONJ a f))))]) THEN
    USE_THEN "fib" (fun f -> LABEL_TAC "co1"
     (MATCH_MP CURVE_COVER_K0_COORDINATE_FIBRE (CONJ c (CONJ a f)))))) THEN
  SIMP_TAC[CURVE_DIVISOR_IMAGE_ITERATE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `\j. IMAGE (sg:B->B) ((pl:num->B->bool) j)`]
   CURVE_COVER_K0_COORDINATE_FIBRE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "co2") THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class of K0 is fixed by the pair iff its coordinates are fixed by tg.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_AUTOMORPHISM_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts sg tg x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_cover_coordinate_automorphism (k,l) h (dom1,pm1) (t,ys,ts)
       (sg,tg) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
     ==> (IMAGE (frag_extend (frag_of o IMAGE sg)) x = x <=>
          !j. j < t
              ==> tg (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                        (t,ys,ts) x j) =
                  curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                    x j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat aut xk" THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "aut" (fun u -> USE_THEN "xk" (fun xk ->
      CONJUNCTS_THEN2 (LABEL_TAC "k1")
       (CONJUNCTS_THEN2 (LABEL_TAC "k2") (LABEL_TAC "k3"))
       (MATCH_MP CURVE_COVER_K0_AUTOMORPHISM
         (CONJ c (CONJ g (CONJ a (CONJ u xk)))))))))) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "k3" (fun th ->
      MP_TAC((SPEC `j:num`) th) THEN
      ASM_REWRITE_TAC[] THEN LABEL_TAC "k3" th) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    SUBGOAL_THEN
     `!j. j < t
          ==> curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
                (t,ys:num->C->bool,ts)
                (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) x) j =
              curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) x j`
    (LABEL_TAC "eq") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
      USE_THEN "k1" (fun k1 -> USE_THEN "xk" (fun xk ->
        USE_THEN "eq" (fun e -> ACCEPT_TAC
         (MATCH_MP CURVE_COVER_K0_COORDINATE_INJECTIVE
           (CONJ c (CONJ g (CONJ a (CONJ k1 (CONJ xk e))))))))))))]);;

(* ========================================================================= *)
(* 8. THE RESIDUE CHARACTERISTIC.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The residue map carries the natural numbers of the base field to those of *)
(* the residue field. So the residue characteristic is a prime p exactly     *)
(* when |p| < 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_OF_NUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !n. ring_of_num k n IN v /\
             s (ring_of_num k n) = ring_of_num fb n`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 5 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "hom")
     (LABEL_TAC "ker")))) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` (LABEL_TAC "sub") THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (v:A->bool) /\ ring_1 k IN v`
   (CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "o")) THENL
   [ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_of_num] THENL
   [CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC `ring_0 k:A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "iv") (LABEL_TAC "ie")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "hom" (MP_TAC o SPECL [`ring_of_num k n:A`; `ring_1 k:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let CURVE_COVER_RESIDUE_CHAR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     prime p
     ==> (ring_char fb = p <=> abv (ring_of_num k p) < &1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov pp" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 7 ths]) THEN
  USE_THEN "cov" (MP_TAC o SPEC `p:num` o MATCH_MP
    CURVE_COVER_RESIDUE_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
  ABBREV_TAC `a:A = ring_of_num k p` THEN
  DISCH_THEN(LABEL_TAC "ak") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "sa")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ker") THEN
  MP_TAC(ISPECL [`fb:C ring`; `p:num`] RING_CHAR_DIVIDES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `a:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` (LABEL_TAC "ik") THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPEC `ring_inv k (a:A)` o el 6 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `a:A`] ABSOLUTE_VALUE_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `a:A`]
    ABSOLUTE_VALUE_POS_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MESON_TAC[REAL_INV_1_LT; REAL_INV_LE_1; REAL_NOT_LE; REAL_NOT_LT]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_k0_saved_interface;;
type_invention_error := mg_cover_k0_saved_tie;;
