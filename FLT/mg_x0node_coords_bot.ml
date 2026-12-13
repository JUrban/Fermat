(* ========================================================================= *)
(* The model of X_0(N q) at a prime q: node coordinates over the rationals   *)
(* at a supersingular place w of X_0(N) in characteristic q, from a function *)
(* that separates w from its Frobenius image.                                *)
(*                                                                           *)
(* Let g be a function of level N over the rationals whose q-expansion has   *)
(* coefficients in the valuation ring v, with reduction gb. The two          *)
(* pullbacks of g to the level N q are g itself and g(T^q), and              *)
(*     x = g(T^q) - g^q,     y = g - g(T^q)^q                                *)
(* are exchanged by the Atkin-Lehner involution. The coefficients of gb lie  *)
(* in the prime field, so gb(T^q) = gb^q: the first residue of x is 0 and    *)
(* the first residue of y is gb - gb^(q^2); the second residues are those of *)
(* the other function. If gb - gb^(q^2) has order 1 at w and at Frobenius w  *)
(* and g is regular at the places of level N that specialize to w, to        *)
(* Frobenius w or to a Frobenius preimage of w, then (x,y) are node          *)
(* coordinates over the rationals at w (X0F_NODE_COORDINATES_BOT): the       *)
(* second reduction of a place of level N q whose first reduction is w is    *)
(* Frobenius w or a Frobenius preimage of w.                                 *)
(*                                                                           *)
(* - RATIONAL_REDUCTION_FROBENIUS_FIXED: the reduction of a rational number  *)
(*   that lies in a subring v of a field, by a homomorphism of v into a      *)
(*   field of characteristic p, is fixed by the p-th power map;              *)
(* - LAURENT_COEFFMAP_RATIONAL_REDUCTION_POW_CHAR: the reduction of a        *)
(*   Laurent series over the rationals with coefficients in v has p-th power *)
(*   its q-expansion by p;                                                   *)
(* - X0_FUNCTION_FIELD_FULL_RATIONAL_LEVEL_MUL: a function of the full field *)
(*   of level n over the rationals and its q-expansion by m lie in the full  *)
(*   field of level n m;                                                     *)
(* - NODE_FIELD_OVER_RATIONALS_EQ_COEFFMAP_IMAGE_FULL: the field generated   *)
(*   over the image of the rationals by j and j(q^n) is the image, under the *)
(*   coefficient map, of the full field of level n over the rationals;       *)
(* - ATKIN_LEHNER_BAR_LEGS: where the Atkin-Lehner involution over the       *)
(*   rationals is an Atkin-Lehner automorphism, its base change exchanges    *)
(*   the two pullbacks of a function of level N.                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0node_coords_bot_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_gauss_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := true;;

let mg_x0node_coords_bot_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Reductions of rational numbers and of series over the rationals           *)
(* ------------------------------------------------------------------------- *)

(* The reduction of a rational number of a subring v of a field l, by a      *)
(* homomorphism red of v into a field of characteristic p, is fixed by the   *)
(* p-th power map: x = a / b in lowest terms, red x times b is a in k, b is  *)
(* not 0 in k (else p would divide a and b), and the p-th power map fixes    *)
(* the integers of k.                                                        *)
let RATIONAL_REDUCTION_FROBENIUS_FIXED = prove
 (`!(l:B ring) (k:A ring) (h:real->B) v (red:B->A) p x.
        field k /\ prime p /\ ring_char k = p /\
        ring_homomorphism(rational_field,l) h /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        rational x /\ h x IN v
        ==> ring_pow k (red(h x)) p = red(h x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk pp ch hh vs hred rx hv" THEN
  USE_THEN "rx" (MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "cop") MP_TAC))) THEN
  REWRITE_TAC[int_eq; int_of_num_th] THEN
  DISCH_THEN(LABEL_TAC "xb" o MATCH_MP (REAL_FIELD
   `~(b:real = &0) /\ x = a / b ==> x * b = a`)) THEN
  SUBGOAL_THEN `!n. (h:real->B)(real_of_int n) = ring_of_int l n`
   (LABEL_TAC "hint") THENL
   [USE_THEN "hh" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (red:B->A)(ring_of_int l n) = ring_of_int k n`
   (LABEL_TAC "rint") THENL
   [USE_THEN "hred" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:real->B) x) (ring_of_int l b) = ring_of_int l a`
   (LABEL_TAC "lab") THENL
   [USE_THEN "hint" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "xb" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "hh" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "rx" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`rational_field`; `b:int`] RING_OF_INT) THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:B->A)((h:real->B) x) IN ring_carrier k /\
    ring_mul k (red(h x)) (ring_of_int k b) = ring_of_int k a`
   (CONJUNCTS_THEN2 (LABEL_TAC "rc") (LABEL_TAC "kab")) THENL
   [MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "rint" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "lab" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int k b:A = ring_0 k)` (LABEL_TAC "bnz") THENL
   [DISCH_THEN(LABEL_TAC "b0") THEN
    SUBGOAL_THEN `ring_of_int k a:A = ring_0 k` (LABEL_TAC "a0") THENL
     [USE_THEN "kab" (SUBST1_TAC o SYM) THEN USE_THEN "b0" SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN USE_THEN "rc" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [USE_THEN "a0" MP_TAC THEN USE_THEN "b0" MP_TAC THEN
      REWRITE_TAC[RING_OF_INT_EQ_0] THEN USE_THEN "ch" SUBST1_TAC THEN
      USE_THEN "cop" MP_TAC THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      DISCH_THEN(fun th -> USE_THEN "pp" (MP_TAC o REWRITE_RULE[th])) THEN
      REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\y:A. ring_pow k y p)`
   (LABEL_TAC "frob") THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (ring_of_int k n:A) p = ring_of_int k n`
   (LABEL_TAC "fint") THENL
   [USE_THEN "frob" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k ((red:B->A)((h:real->B) x)) p) (ring_of_int k b) =
    ring_mul k (red(h x)) (ring_of_int k b)`
  ASSUME_TAC THENL
   [USE_THEN "kab" SUBST1_TAC THEN
    USE_THEN "fint" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    USE_THEN "kab" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_int k b:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; RING_POW]);;

(* The reduction gb of a Laurent series over the rationals whose image over  *)
(* l has coefficients in v satisfies gb^p = gb(T^p): its coefficients are    *)
(* reductions of rational numbers.                                           *)
let LAURENT_COEFFMAP_RATIONAL_REDUCTION_POW_CHAR = prove
 (`!(l:B ring) (k:A ring) (h:real->B) v (red:B->A) p z.
        field l /\ field k /\ prime p /\ ring_char k = p /\
        ring_homomorphism(rational_field,l) h /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        z IN ring_carrier(laurent_field rational_field) /\
        laurent_coeffmap (rational_field,l) h z IN laurent_integral_coeffs l v
        ==> ring_pow (laurent_field k)
              (laurent_coeffmap (l,k) red
                (laurent_coeffmap (rational_field,l) h z)) p =
            laurent_qexpand k p
              (laurent_coeffmap (l,k) red
                (laurent_coeffmap (rational_field,l) h z))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fl fk pp ch hh vs hred gq fi" THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `laurent_coeffmap (rational_field,l) (h:real->B) z`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zcoef")) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                 `z:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(LABEL_TAC "fcoef" o CONJUNCT2) THEN
  MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_FIXED THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL
   [`l:B ring`; `k:A ring`; `h:real->B`; `v:B->bool`; `red:B->A`; `p:num`;
    `laurent_coeff rational_field i
       (z:((1->num)->real)#((1->num)->real)->bool)`]
   RATIONAL_REDUCTION_FROBENIUS_FIXED) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`;
                   `z:((1->num)->real)#((1->num)->real)->bool`; `i:int`]
      LAURENT_COEFF_IN_CARRIER) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD];
    USE_THEN "fi" MP_TAC THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
    USE_THEN "fcoef" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The two maps of the level n into the level n m over the rationals, and    *)
(* the Atkin-Lehner involution on the two pullbacks                          *)
(* ------------------------------------------------------------------------- *)

(* A function of the full field of level n over the rationals and its        *)
(* q-expansion by m lie in the full field of level n m.                      *)
let X0_FUNCTION_FIELD_FULL_RATIONAL_LEVEL_MUL = prove
 (`!n m z.
        ~(m = 0) /\
        z IN ring_carrier(x0_function_field_full rational_field n)
        ==> z IN ring_carrier(x0_function_field_full rational_field (n * m)) /\
            laurent_qexpand rational_field m z IN
            ring_carrier(x0_function_field_full rational_field (n * m))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `I:real->real`; `n:num`; `m:num`;
                   `z:((1->num)->real)#((1->num)->real)->bool`]
      HECKE_ALPHA_BAR_IN);
    MP_TAC(ISPECL [`rational_field`; `I:real->real`; `n:num`; `m:num`;
                   `z:((1->num)->real)#((1->num)->real)->bool`]
      HECKE_BETA_BAR_IN)] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
               RING_HOMOMORPHISM_I; hecke_alpha_bar; hecke_beta_bar]);;

(* The field generated over the image of the rationals by j and j(q^n) is    *)
(* the image, under the coefficient map, of the full field of level n over   *)
(* the rationals: over the rationals the full field is generated by j and    *)
(* j(q^n), and the subfield generated by the image of a set under a          *)
(* monomorphism is the image of the subfield that the set generates.         *)
let NODE_FIELD_OVER_RATIONALS_EQ_COEFFMAP_IMAGE_FULL = prove
 (`!(l:B ring) (h:real->B) n.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0)
        ==> node_field_over l n (IMAGE h (ring_carrier rational_field)) =
            IMAGE (laurent_coeffmap (rational_field,l) h)
                  (ring_carrier(x0_function_field_full rational_field n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM X0_FUNCTION_FIELD_EQ_FULL] THEN
  REWRITE_TAC[node_field_over; x0_function_field] THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`; `laurent_field (l:B ring)`;
    `laurent_coeffmap (rational_field,l) (h:real->B)`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     {modular_jq rational_field,
      laurent_qexpand rational_field n (modular_jq rational_field)}`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_monomorphism] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP;
                   FIELD_RATIONAL_FIELD] THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_INJECTIVE THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                  EMPTY_SUBSET] THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND;
                   FIELD_RATIONAL_FIELD];
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND;
               FIELD_RATIONAL_FIELD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:C->D) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD]);;

(* Where the Atkin-Lehner involution of the full field of level N q over the *)
(* rationals is an Atkin-Lehner automorphism, its base change exchanges the  *)
(* two pullbacks of a function of level N (the involution lies in the Galois *)
(* group without any condition).                                             *)
let ATKIN_LEHNER_BAR_LEGS = prove
 (`!(k0:B ring) (hq:real->B) N q x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0) /\
        is_atkin_lehner_aut_full N q (atkin_lehner_involution_full N q) /\
        x IN ring_carrier(modular_function_field_bar k0 hq N)
        ==> atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
            hecke_beta_bar k0 N q x /\
            atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
            hecke_alpha_bar k0 N q x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_function_field_bar; ATKIN_LEHNER_BAR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `atkin_lehner_involution_full N q`]
    GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Node coordinates over the rationals from a separating function            *)
(* ------------------------------------------------------------------------- *)

(* Simplification, and rewriting, with the assumptions of the given labels   *)
(* and a list of theorems, and with no other assumption.                     *)
let mg_x0ncb_simp labs ths : tactic =
  fun (asl,w) -> SIMP_TAC (map (fun s -> assoc s asl) labs @ ths) (asl,w);;

let mg_x0ncb_rw labs ths : tactic =
  fun (asl,w) -> REWRITE_TAC (map (fun s -> assoc s asl) labs @ ths) (asl,w);;

(* The two functions of the proof below written out (their definitions have  *)
(* the labels xdef and ydef there).                                          *)
let mg_x0ncb_expand : tactic =
  USE_THEN "xdef" (SUBST1_TAC o SYM) THEN USE_THEN "ydef" (SUBST1_TAC o SYM);;

let X0F_NODE_COORDINATES_BOT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 w g0 f gb.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\
   is_atkin_lehner_aut_full N q (atkin_lehner_involution_full N q) /\
   w IN ss_places q N k /\
   g0 IN ring_carrier(x0_function_field_full rational_field N) /\
   f IN ring_carrier(modular_function_field_bar k0 hq N) /\ gb IN
       ring_carrier(x0_function_field k N) /\
   f = laurent_coeffmap (rational_field,k0) hq g0 /\
   f IN laurent_integral_coeffs k0 v /\
   gb = laurent_coeffmap (k0,k) red f /\
   curve_ord (x0_function_field k N) w
     (ring_sub (x0_function_field k N) gb (ring_pow (x0_function_field k N)
         gb (q EXP 2))) = &1 /\
   curve_ord (x0_function_field k N) (IMAGE (FST(arith_frob_c k q N)) w)
     (ring_sub (x0_function_field k N) gb (ring_pow (x0_function_field k N)
         gb (q EXP 2))) = &1 /\
   (!U. curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const
       k0) U /\
        (sp U = w \/ frob_on_places_geom_level k q N (sp U) = w \/ sp U =
            frob_on_places_geom_level k q N w)
        ==> f IN U)
   ==> ?x y. prolong_tuple_node_coordinates k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) (IMAGE hq (ring_carrier
       rational_field)) w (x,y)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq nz vlo fk ch hred ha hb ps fkr hres imr kres \
             pt ack al wss g0c fc gbc feq fint gbeq ow ofw hpole" THEN
  REMOVE_THEN "feq" (LABEL_TAC "feq" o SYM) THEN
  REMOVE_THEN "gbeq" (LABEL_TAC "gbeq" o SYM) THEN
  USE_THEN "alg" (LABEL_TAC "hqh" o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  USE_THEN "vlo" (LABEL_TAC "vs" o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  USE_THEN "vs" (LABEL_TAC "vsub" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  USE_THEN "pq" (LABEL_TAC "qz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "ps" (LABEL_TAC "d1" o GEN_REWRITE_RULE I [place_spec_d1] o
    el 6 o CONJUNCTS o GEN_REWRITE_RULE I [place_specialization]) THEN
  SUBGOAL_THEN
   `(g0:((1->num)->real)#((1->num)->real)->bool) IN
    ring_carrier(laurent_field rational_field)`
   (LABEL_TAC "g0l") THENL
   [USE_THEN "g0c" MP_TAC THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN
    REWRITE_TAC[x0_function_field_full; SUBRING_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* the two pullbacks of f lie in the field of level N q, with            *)
  (* coefficients in v                                                     *)
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    laurent_qexpand k0 q f IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
   (CONJUNCTS_THEN2 (LABEL_TAC "fF") (LABEL_TAC "bF")) THENL
   [mg_x0node_vars ["k0"; "hq"; "N"; "q"; "f"] (fun vs ->
      MP_TAC(ISPECL vs HECKE_ALPHA_BAR_IN) THEN
      MP_TAC(ISPECL vs HECKE_BETA_BAR_IN)) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar;
                    GSYM modular_function_field_bar] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 q (f:((1->num)->B)#((1->num)->B)->bool) IN
    laurent_integral_coeffs k0 v`
   (LABEL_TAC "bint") THENL
   [MATCH_MP_TAC LAURENT_QEXPAND_INTEGRAL_COEFFS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_integral_coeffs (k0:B ring) v subring_of laurent_field k0`
   (LABEL_TAC "isub") THENL
   [MATCH_MP_TAC LAURENT_INTEGRAL_COEFFS_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))
    subring_of laurent_field k0`
   (LABEL_TAC "fsub") THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBRING_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k0) (f:((1->num)->B)#((1->num)->B)->bool) q IN
    laurent_integral_coeffs k0 v /\
    ring_pow (laurent_field k0) (laurent_qexpand k0 q f) q IN
    laurent_integral_coeffs k0 v`
   (CONJUNCTS_THEN2 (LABEL_TAC "fqi") (LABEL_TAC "bqi")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the two functions *)
  ABBREV_TAC
   `xx = ring_sub (laurent_field (k0:B ring)) (laurent_qexpand k0 q f)
                  (ring_pow (laurent_field k0) f q)` THEN
  POP_ASSUM(LABEL_TAC "xdef") THEN
  ABBREV_TAC
   `yy = ring_sub (laurent_field (k0:B ring)) f
           (ring_pow (laurent_field k0) (laurent_qexpand k0 q f) q)` THEN
  POP_ASSUM(LABEL_TAC "ydef") THEN
  SUBGOAL_THEN
   `(xx:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs k0 v /\
    yy IN laurent_integral_coeffs k0 v /\
    xx IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    yy IN ring_carrier(modular_function_field_bar k0 hq (N * q))`
   (CONJUNCTS_THEN2 (LABEL_TAC "xi") (CONJUNCTS_THEN2 (LABEL_TAC "yi")
     (CONJUNCTS_THEN2 (LABEL_TAC "xF") (LABEL_TAC "yF")))) THENL
   [mg_x0ncb_expand THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the first residues: the coefficientwise reductions *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"]
   (fun vs ->
      mg_x0node_vars ["yy"] (fun ys ->
        MP_TAC(ISPECL (vs @ ys) X0NQ_TUPLE_INTEGRAL_RESIDUE)) THEN
      mg_x0node_vars ["xx"] (fun xs ->
        MP_TAC(ISPECL (vs @ xs) X0NQ_TUPLE_INTEGRAL_RESIDUE))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw1") (LABEL_TAC "r1x")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yw1") (LABEL_TAC "r1y")) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "chom")] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `laurent_integral_coeffs (k0:B ring) v`;
    `laurent_field (k:A ring)`; `laurent_coeffmap (k0,k) (red:B->A)`]
   RING_HOMOMORPHISM_FROM_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cpow" o el 3 o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `laurent_integral_coeffs (k0:B ring) v`;
    `laurent_field (k:A ring)`; `laurent_coeffmap (k0,k) (red:B->A)`]
   RING_HOMOMORPHISM_FROM_SUBRING_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "csub" o CONJUNCT1)] THEN
  mg_x0node_vars ["k0"; "k"; "v"; "red"; "f"] (fun vs ->
    MP_TAC(ISPECL vs LAURENT_COEFFMAP_INTEGRAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gbl" o CONJUNCT1) THEN
  mg_x0node_vars ["k0"; "k"; "v"; "red"; "q"; "f"] (fun vs ->
    MP_TAC(ISPECL vs LAURENT_COEFFMAP_INTEGRAL_QEXPAND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cq") THEN
  mg_x0node_vars ["k0"; "k"; "hq"; "v"; "red"; "q"; "g0"] (fun vs ->
    MP_TAC(ISPECL vs LAURENT_COEFFMAP_RATIONAL_REDUCTION_POW_CHAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "frob") THEN
  mg_x0node_vars ["k"; "q"; "gb"] (fun vs ->
    MP_TAC(ISPECL vs LAURENT_QEXPAND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qgl" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0,k) (red:B->A) xx = ring_0(x0_function_field k N) /\
    laurent_coeffmap (k0,k) red yy =
    ring_sub (x0_function_field k N) gb
             (ring_pow (x0_function_field k N) gb (q EXP 2))`
   (CONJUNCTS_THEN2
     (fun th -> REMOVE_THEN "r1x" (fun r -> LABEL_TAC "x1" (TRANS r th)))
     (fun th -> REMOVE_THEN "r1y" (fun r -> LABEL_TAC "y1" (TRANS r th))))
  THENL
   [mg_x0ncb_expand THEN CONJ_TAC THENL
     [mg_x0ncb_simp
       ["csub"; "cpow"; "bint"; "fint"; "fqi"; "cq"; "gbeq"; "frob"; "qgl"]
       [RING_SUB_REFL; x0_function_field; SUBFIELD_GENERATED];
      mg_x0ncb_simp
       ["csub"; "cpow"; "bint"; "fint"; "bqi"; "cq"; "gbeq"]
       [x0_function_field; RING_SUB_SUBFIELD_GENERATED;
        RING_POW_SUBFIELD_GENERATED; EXP_2] THEN
      USE_THEN "frob" (fun th -> REWRITE_TAC[GSYM th]) THEN
      mg_x0ncb_simp ["gbl"] [RING_POW_POW]];
    ALL_TAC] THEN
  (* the Atkin-Lehner involution exchanges the two functions *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM o CONJUNCT1) THEN
  REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(LABEL_TAC "alhom" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  mg_x0node_vars ["k0"; "hq"; "N"; "q"; "f"] (fun vs ->
    MP_TAC(ISPECL vs ATKIN_LEHNER_BAR_LEGS)) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "alf") (LABEL_TAC "alb")) THEN
  SUBGOAL_THEN
   `atkin_lehner_bar (k0:B ring) hq N q xx = yy /\
    atkin_lehner_bar k0 hq N q yy = xx`
   (CONJUNCTS_THEN2 (LABEL_TAC "alx") (LABEL_TAC "aly")) THENL
   [mg_x0ncb_expand THEN
    REWRITE_TAC[ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
    USE_THEN "alhom" (fun th ->
      mg_x0ncb_simp ["fF"; "bF"; "alf"; "alb"]
       [MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
    ALL_TAC] THEN
  (* the second valuation ring and the second residues *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"]
   (fun vs ->
      mg_x0node_vars ["yy"] (fun ys ->
        MP_TAC(ISPECL (vs @ ys) X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED)) THEN
      mg_x0node_vars ["xx"] (fun xs ->
        MP_TAC(ISPECL (vs @ xs) X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yw2") (LABEL_TAC "y2") o
    CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw2") (LABEL_TAC "x2") o
    CONJUNCT1) THEN
  (* the places of level N q whose first reduction is w *)
  SUBGOAL_THEN
   `!W. curve_place (k0,modular_function_field_bar (k0:B ring) hq (N * q))
          (laurent_const k0) W /\
        place_spec_reduce_fst k0 hq N q sp W =
        (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
        ==> xx IN W /\ yy IN W`
   (LABEL_TAC "plc") THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    REWRITE_TAC[place_spec_reduce_fst] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cpw") (LABEL_TAC "spw")) THEN
    mg_x0node_vars ["k0"; "hq"; "N"; "q"; "W"] (fun vs ->
      MP_TAC(ISPECL vs X0NQ_RESTRICT_PLACES)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "pb")) THEN
    SUBGOAL_THEN
     `(f:((1->num)->B)#((1->num)->B)->bool) IN W /\
      laurent_qexpand k0 q f IN W`
     (CONJUNCTS_THEN2 (LABEL_TAC "fW") (LABEL_TAC "bW")) THENL
     [CONJ_TAC THENL
       [USE_THEN "hpole" (MP_TAC o SPEC
         `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)
               /\ hecke_alpha_bar k0 N q x IN W}`) THEN
        mg_x0ncb_rw ["pa"; "spw"] [] THEN
        REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN SIMP_TAC[];
        USE_THEN "hpole" (MP_TAC o SPEC
         `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)
               /\ hecke_beta_bar k0 N q x IN W}`) THEN
        USE_THEN "d1" (MP_TAC o SPEC
         `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
        mg_x0ncb_rw ["cpw"; "spw"; "pb"] [] THEN
        REWRITE_TAC[IN_ELIM_THM; hecke_beta_bar] THEN SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `W subring_of modular_function_field_bar (k0:B ring) hq (N * q)`
     (LABEL_TAC "wsub") THENL
     [USE_THEN "cpw" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [valuation_subring] o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_place]);
      ALL_TAC] THEN
    mg_x0ncb_expand THEN
    REWRITE_TAC[ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_OPERATIONS] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    mg_x0ncb_simp ["wsub"; "fW"; "bW"] [] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN mg_x0ncb_simp ["wsub"; "fW"; "bW"] [];
    ALL_TAC] THEN
  (* the field over the image of the rationals *)
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    node_field_over k0 (N * q) (IMAGE hq (ring_carrier rational_field)) /\
    laurent_qexpand k0 q f IN
    node_field_over k0 (N * q) (IMAGE hq (ring_carrier rational_field))`
   (CONJUNCTS_THEN2 (LABEL_TAC "fK") (LABEL_TAC "bK")) THENL
   [mg_x0node_vars ["N"; "q"; "g0"] (fun vs ->
      MP_TAC(SPECL vs X0_FUNCTION_FIELD_FULL_RATIONAL_LEVEL_MUL)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`; `q:num`;
                   `g0:((1->num)->real)#((1->num)->real)->bool`]
      LAURENT_COEFFMAP_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      NODE_FIELD_OVER_RATIONALS_EQ_COEFFMAP_IMAGE_FULL) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `g0:((1->num)->real)#((1->num)->real)->bool` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC
       `laurent_qexpand rational_field q
          (g0:((1->num)->real)#((1->num)->real)->bool)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xx:((1->num)->B)#((1->num)->B)->bool) IN
    node_field_over k0 (N * q) (IMAGE hq (ring_carrier rational_field)) /\
    yy IN
    node_field_over k0 (N * q) (IMAGE hq (ring_carrier rational_field))`
   (CONJUNCTS_THEN2 (LABEL_TAC "xK") (LABEL_TAC "yK")) THENL
   [SUBGOAL_THEN
     `node_field_over (k0:B ring) (N * q)
        (IMAGE hq (ring_carrier rational_field))
      subring_of laurent_field k0`
     (LABEL_TAC "ksub") THENL
     [REWRITE_TAC[node_field_over; SUBRING_SUBFIELD_GENERATED]; ALL_TAC] THEN
    mg_x0ncb_expand THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    mg_x0ncb_simp ["ksub"; "fK"; "bK"] [] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN mg_x0ncb_simp ["ksub"; "fK"; "bK"] [];
    ALL_TAC] THEN
  (* the node coordinates *)
  mg_x0node_vars ["xx"; "yy"] (fun vs -> MAP_EVERY EXISTS_TAC vs) THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_COORDINATES;
              PROLONG_TUPLE_NODE_INTEGERS_OVER;
              PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
  mg_x0ncb_simp
   ["xw1"; "xw2"; "yw1"; "yw2"; "xK"; "yK"; "x2"; "y2"; "x1"; "y1";
    "ow"; "ofw"] [] THEN
  USE_THEN "plc" (fun th -> MESON_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_coords_bot_saved_interface;;
type_invention_error := mg_x0node_coords_bot_saved_tie;;
