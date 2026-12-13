(* ========================================================================= *)
(* THE KERNEL OF THE SPECIALIZATION OF J_0(N) AT A PRIME q NOT DIVIDING N:   *)
(* THE FROBENIUS ELEMENTS AND, FOR PRIME LEVEL, THE CUSP RULE.               *)
(*                                                                           *)
(* The setting: a place specialization of X_0(N) at q (place_specialization  *)
(* of FLT/modcurve_placespecdef.ml: k0 a field with a homomorphism hq        *)
(* of the rationals, v a valuation ring of k0 with residue map red onto the  *)
(* field k of characteristic q, sp a map of the places of the function       *)
(* field of X_0(N) over k0 to those over k with the laws d0 to d7) whose     *)
(* place map sp is the place map of a covering with one component (FLT/      *)
(* mg_cover_one.ml: good reduction). The specialization curve_chart_sp of    *)
(* the covering maps J_0(N) = Pic0 over k0 onto Pic0 of the residue curve;   *)
(* its kernel is the object of this file.                                    *)
(*                                                                           *)
(* 1. X0_COVERING_SP_FROBENIUS  For a Frobenius element sg at (v,m): the     *)
(*    specialization of the image of a class under sg is the image of its    *)
(*    specialization under the endomorphism te of Pic0 of the residue curve  *)
(*    induced by the Frobenius substitution (X0_PIC0_FROBENIUS_ITERATE_      *)
(*    FIXED_FINITE): the law d6 of the place map on classes.                 *)
(* 2. X0_COVERING_KERNEL_FROBENIUS  The kernel is stable under sg, and one   *)
(*    multiple M other than 0 carries every class fixed by sg into the       *)
(*    kernel (the classes of the residue curve fixed by te are finitely      *)
(*    many).                                                                 *)
(* 3. X0_COVERING_KERNEL_CUSP_RULE  Prime level p: for a place x of degree   *)
(*    one at which j has the value j1 outside v and j_p the value j2: if     *)
(*    j2 / j1^p is a unit of v the class of x - (infinity) lies in the       *)
(*    kernel, if j2^p / j1 is a unit of v the class of x - (0) does (the     *)
(*    cusp rule on places of FLT/mg_x0door_cusps.ml: x and the cusp          *)
(*    have the same image under the place map, so the reduction of the       *)
(*    divisor is 0).                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0door_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0door_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_fin.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mazurdoor.ml";;
type_invention_error := true;;

let mg_x0door_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE FROBENIUS ELEMENTS AND THE KERNEL.                                 *)
(* ========================================================================= *)

let X0_COVERING_KERNEL_FROBENIUS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv w0 r0
    sp sppic sg.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        (!a. a IN ring_carrier k
             ==> ?n. 0 < n /\ ring_pow k a (q EXP n) = a) /\
        IMAGE red v = ring_carrier k /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_one_component_covering
         (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
         (v,abv) (x0_function_field k N,laurent_const k o red) (w0,r0)
         ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) W},sp) /\
        sg IN group_carrier(galois_group (rational_field,k0) hq) /\
        is_frobenius_at (rational_field,k0) hq (v,m) q sg
        ==> (!x. x IN group_kernel
                       (jzero k0 hq N,
                        curve_pic0
                         (subfield_generated (x0_function_field k N)
                           (IMAGE (laurent_const k o red) v),
                          x0_function_field k N) I)
                       (curve_chart_sp
                         ({W | curve_place
                                (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp))
                 ==> IMAGE (frag_extend
                             (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                           x IN
                     group_kernel
                       (jzero k0 hq N,
                        curve_pic0
                         (subfield_generated (x0_function_field k N)
                           (IMAGE (laurent_const k o red) v),
                          x0_function_field k N) I)
                       (curve_chart_sp
                         ({W | curve_place
                                (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp))) /\
            ?M. ~(M = 0) /\
                !z. z IN group_carrier (jzero k0 hq N) /\
                    IMAGE (frag_extend
                            (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg)))
                          z = z
                    ==> group_pow (jzero k0 hq N) z M IN
                        group_kernel
                         (jzero k0 hq N,
                          curve_pic0
                           (subfield_generated (x0_function_field k N)
                             (IMAGE (laurent_const k o red) v),
                            x0_function_field k N) I)
                         (curve_chart_sp
                           ({W | curve_place
                                  (k0,modular_function_field_bar k0 hq N)
                                  (laurent_const k0) W},sp))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hh ack pq ch nz fix im ps cov sgg frob" THEN
  REWRITE_TAC[jzero] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fe" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "fl" (el 1 ths) THEN LABEL_TAC "kb" (el 9 ths) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_CHART_SP_HOMOMORPHISM th) THEN
    LABEL_TAC "csp" (MATCH_MP CURVE_CHART_SP th)) THEN
  (* Pic0 of the residue curve over the image of its constants is Pic0   *)
  (* over k                                                               *)
  MP_TAC(ISPECL
   [`subfield_generated (x0_function_field (k:A ring) N)
       (IMAGE (laurent_const k o (red:B->A)) v)`;
    `k:A ring`; `x0_function_field (k:A ring) N`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_const (k:A ring)`] CURVE_CONSTANTS_IMAGE_CONG) THEN
  ANTS_TAC THENL
   [USE_THEN "kb" (fun th -> REWRITE_TAC[th; IMAGE_I]) THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[IMAGE_o; th]);
    DISCH_THEN(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
      LABEL_TAC "cong" th)] THEN
  (* the endomorphism of Pic0 of the residue curve induced by Frobenius *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let tev = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN tev (CONJUNCTS_THEN2 (LABEL_TAC "teh")
     (CONJUNCTS_THEN2 (LABEL_TAC "tec") (LABEL_TAC "tef"))) th) THEN
  (* sg acts on the function field through the coefficients *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `sg:B->B`]
    MODULAR_FUNCTION_FIELD_BAR_GALOIS_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cma")
   (CONJUNCTS_THEN2 (LABEL_TAC "sga") (LABEL_TAC "sl"))) THEN
  (* the law of the place map at a Frobenius element *)
  USE_THEN "ps" (MP_TAC o
    find (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                    "place_spec_d6_frobenius") o
    CONJUNCTS o GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d6_frobenius] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "d6") THEN
  (* the law on classes: SP (sg x) = te (SP x) *)
  SUBGOAL_THEN
   `!x. x IN group_carrier
              (curve_pic0 (k0,modular_function_field_bar k0 hq N)
                          (laurent_const k0))
        ==> curve_chart_sp
             ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                               (laurent_const k0) W},
              (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                  ((((1->num)->A)#((1->num)->A)->bool)->bool)))
             (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k0,k0) (sg:B->B))))
                    x) =
            te (curve_chart_sp
                 ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                   (laurent_const k0) W},sp) x)`
  (LABEL_TAC "eqv") THENL
   [X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
      `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring) o (red:B->A)`;
      `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r0:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq N)
                        (laurent_const k0) W}`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `laurent_coeffmap (k0,k0) (sg:B->B)`; `sg:B->B`;
      `frob_on_places_geom_level (k:A ring) q N`;
      `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_CHART_SP_IMAGE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "csp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
      `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring) o (red:B->A)`;
      `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r0:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq N)
                        (laurent_const k0) W}`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_CHART_REDUCTION_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "tec" (MP_TAC o SPEC
     `curve_chart_reduction
       ({W | curve_place (k0,modular_function_field_bar (k0:B ring) hq N)
                         (laurent_const k0) W},
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)))
       (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `curve_chart_reduction
        ({W | curve_place (k0,modular_function_field_bar (k0:B ring) hq N)
                          (laurent_const k0) W},
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool)))
        (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
     X0_FUNCTION_FIELD_QEXPAND_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
   [(* the kernel is stable under sg *)
    X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`; `laurent_coeffmap (k0,k0) (sg:B->B)`;
        `sg:B->B`] CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      USE_THEN "eqv" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "teh" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism])];
    ALL_TAC] THEN
  (* the classes of the residue curve fixed by te: one exponent kills them *)
  USE_THEN "teh" (fun teh -> USE_THEN "tef" (fun tef ->
    MP_TAC(MATCH_MP GROUP_ENDOMORPHISM_FIXED_FINITE_EXPONENT
     (CONJ teh (REWRITE_RULE[num_CONV `1`; ITER; LT_0]
                 (SPEC `1` tef)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kill"))) THEN
  EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  USE_THEN "kill" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "eqv" (fun th -> FIRST_ASSUM(fun zc ->
      MP_TAC(MATCH_MP th zc))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ========================================================================= *)
(* 2. THE INERTIA GROUP: A DISPLACEMENT LIES IN THE KERNEL.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a in the inertia group at (v,m) and any class z of J_0(N), a z is a   *)
(* class and a z / z has trivial specialization: the place map does not      *)
(* change under                                                              *)
(* the inertia group (the law d6 of the place specialization), so the        *)
(* specialization of a z is that of z (CURVE_CHART_SP_IMAGE).                *)
(* ------------------------------------------------------------------------- *)

let X0_COVERING_KERNEL_INERTIA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv w0 r0
    sp sppic a z.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_one_component_covering
         (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
         (v,abv) (x0_function_field k N,laurent_const k o red) (w0,r0)
         ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) W},sp) /\
        a IN group_carrier(galois_group (rational_field,k0) hq) /\
        a IN group_carrier(inertia_group (rational_field,k0) hq
                             (subring_generated k0 v) m) /\
        z IN group_carrier (jzero k0 hq N)
        ==> IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k0,k0) a))) z IN
            group_carrier (jzero k0 hq N) /\
            group_div (jzero k0 hq N)
              (IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k0,k0) a))) z)
              z IN
            group_kernel
             (jzero k0 hq N,
              curve_pic0
               (subfield_generated (x0_function_field k N)
                 (IMAGE (laurent_const k o red) v),
                x0_function_field k N) I)
             (curve_chart_sp
               ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                 (laurent_const k0) W},sp))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero] THEN
  INTRO_TAC "fk0 hh ps cov ag ai zc" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fe" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_CHART_SP_HOMOMORPHISM th)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `a:B->B`]
    MODULAR_FUNCTION_FIELD_BAR_GALOIS_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cma")
   (CONJUNCTS_THEN2 (LABEL_TAC "sga") (LABEL_TAC "sl"))) THEN
  USE_THEN "ps" (MP_TAC o
    find (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                    "place_spec_d6_inertia") o
    CONJUNCTS o GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d6_inertia] THEN
  DISCH_THEN(MP_TAC o SPEC `a:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "d6") THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0,k0) (a:B->B))))
          (z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
    group_carrier
     (curve_pic0 (k0,modular_function_field_bar k0 hq N) (laurent_const k0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`; `laurent_coeffmap (k0,k0) (a:B->B)`;
      `a:B->B`] CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_chart_sp
     ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                       (laurent_const k0) W},
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)))
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0,k0) (a:B->B))))
            z) =
    curve_chart_sp
     ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                       (laurent_const k0) W},sp) z`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_SP_IMAGE) th)) THEN
    DISCH_THEN(MP_TAC o SPEC `laurent_coeffmap (k0,k0) (a:B->B)`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `a:B->B` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "d6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_DIV] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN
  USE_THEN "hom" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. PRIME LEVEL: THE CUSP RULE ON CLASSES.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* x / y and y / x are inverse.                                              *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_DIV_INVERSE = prove
 (`!r (x:A) y.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(x = ring_0 r) /\ ~(y = ring_0 r)
        ==> ring_mul r (ring_div r x y) (ring_div r y x) = ring_1 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (x:A) y ix iy.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ix IN ring_carrier r /\ iy IN ring_carrier r /\
        ring_mul r x ix = ring_1 r /\ ring_mul r y iy = ring_1 r
        ==> ring_mul r (ring_mul r x iy) (ring_mul r y ix) = ring_1 r`) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of a subring v of a field into a field does not send to    *)
(* 0 a quotient a / b that lies in v with its inverse b / a.                 *)
(* ------------------------------------------------------------------------- *)

let SUBRING_HOMOMORPHISM_QUOTIENT_NONZERO = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) a b.
        field k0 /\ field k /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        a IN ring_carrier k0 /\ b IN ring_carrier k0 /\
        ~(a = ring_0 k0) /\ ~(b = ring_0 k0) /\
        ring_div k0 a b IN v /\ ring_div k0 b a IN v
        ==> ~(red (ring_div k0 a b) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`ring_div k0 (a:B) b`; `ring_div k0 (b:B) a`]
                 (el 6 (CONJUNCTS th)))) THEN
  ASM_SIMP_TAC[FIELD_DIV_MUL_DIV_INVERSE; RING_MUL_LZERO; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* For a covering with one component, two places with the same image under   *)
(* the place map: the class of their difference has trivial specialization.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_PLACE_DIFF = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm x y.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_place (k,l) h x /\ curve_place (k,l) h y /\ pm x = pm y
     ==> right_coset (free_abelian_group {P | curve_place (k,l) h P})
           (curve_principal_divisors (k,l) h INTER
            {c | curve_divisor_degree (k,l) h c = &0})
           (place_diff x y) IN
         group_kernel
          (curve_pic0 (k,l) h,
           curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
          (curve_chart_sp (dom,pm))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov px py eq" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fl" (el 1 ths) THEN LABEL_TAC "d1" (el 4 ths) THEN
    LABEL_TAC "ffb" (el 6 ths) THEN
    LABEL_TAC "pl" (MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "csp" (MATCH_MP CURVE_CHART_SP th)) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM; place_diff] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `x:B->bool`; `y:B->bool`]
     CURVE_PIC0_PLACE_DIFF_CLASS) THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                 INT_SUB_REFL];
    USE_THEN "csp" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_SUB; FRAG_EXTEND_OF;
                    o_THM] THEN
    REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) x = frag_0`] THEN
    MATCH_MP_TAC CURVE_PIC0_COSET_0 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE CUSP RULE. Prime level p; x a place at which j has the value j1       *)
(* outside v and j_p the value j2. If j2 / j1^p is a unit of v, the class of *)
(* x - (infinity) has trivial specialization; if j2^p / j1 is a unit of v,   *)
(* the class of x - (0) has.                                                 *)
(* ------------------------------------------------------------------------- *)

let X0_COVERING_KERNEL_CUSP_RULE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) p q v m (red:B->A) abv w0 r0
    sp sppic x j1 j2.
        perfect_field k /\ field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ prime p /\
        v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq p q v m red sp sppic /\
        curve_one_component_covering
         (k0,modular_function_field_bar k0 hq p) (laurent_const k0)
         (v,abv) (x0_function_field k p,laurent_const k o red) (w0,r0)
         ({W | curve_place (k0,modular_function_field_bar k0 hq p)
                           (laurent_const k0) W},sp) /\
        curve_place (k0,modular_function_field_bar k0 hq p)
                    (laurent_const k0) x /\
        j1 IN ring_carrier k0 /\ j2 IN ring_carrier k0 /\
        &0 < curve_ord (modular_function_field_bar k0 hq p) x
              (ring_sub (modular_function_field_bar k0 hq p)
                (modular_jq k0) (laurent_const k0 j1)) /\
        &0 < curve_ord (modular_function_field_bar k0 hq p) x
              (ring_sub (modular_function_field_bar k0 hq p)
                (laurent_qexpand k0 p (modular_jq k0))
                (laurent_const k0 j2)) /\
        ~(j1 IN v)
        ==> (~(j2 = ring_0 k0) /\
             ring_div k0 j2 (ring_pow k0 j1 p) IN v /\
             ring_div k0 (ring_pow k0 j1 p) j2 IN v
             ==> right_coset
                  (free_abelian_group
                    {w | curve_place (k0,modular_function_field_bar k0 hq p)
                                     (laurent_const k0) w})
                  (curve_principal_divisors
                    (k0,modular_function_field_bar k0 hq p)
                    (laurent_const k0) INTER
                   {d | curve_divisor_degree
                         (k0,modular_function_field_bar k0 hq p)
                         (laurent_const k0) d = &0})
                  (place_diff x (cusp_infty_bar k0 hq p)) IN
                 group_kernel
                  (jzero k0 hq p,
                   curve_pic0
                    (subfield_generated (x0_function_field k p)
                      (IMAGE (laurent_const k o red) v),
                     x0_function_field k p) I)
                  (curve_chart_sp
                    ({W | curve_place
                           (k0,modular_function_field_bar k0 hq p)
                           (laurent_const k0) W},sp))) /\
            (~(ring_pow k0 j2 p = ring_0 k0) /\
             ring_div k0 (ring_pow k0 j2 p) j1 IN v /\
             ring_div k0 j1 (ring_pow k0 j2 p) IN v
             ==> right_coset
                  (free_abelian_group
                    {w | curve_place (k0,modular_function_field_bar k0 hq p)
                                     (laurent_const k0) w})
                  (curve_principal_divisors
                    (k0,modular_function_field_bar k0 hq p)
                    (laurent_const k0) INTER
                   {d | curve_divisor_degree
                         (k0,modular_function_field_bar k0 hq p)
                         (laurent_const k0) d = &0})
                  (place_diff x (cusp_zero_bar k0 hq p)) IN
                 group_kernel
                  (jzero k0 hq p,
                   curve_pic0
                    (subfield_generated (x0_function_field k p)
                      (IMAGE (laurent_const k o red) v),
                     x0_function_field k p) I)
                  (curve_chart_sp
                    ({W | curve_place
                           (k0,modular_function_field_bar k0 hq p)
                           (laurent_const k0) W},sp)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero] THEN
  INTRO_TAC "pf fk0 hh pp vs hr ps cov px j1c j2c o1 o2 j1v" THEN
  USE_THEN "pf" (ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  (* j and j_p as the elements of the base change *)
  SUBGOAL_THEN
   `modular_jq (k0:B ring) = modular_jbar k0 hq /\
    laurent_qexpand k0 p (modular_jq k0) = modular_jnbar k0 hq p`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th; CONJUNCT1 th]))
  THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "fe" (el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    USE_THEN "px" (fun px -> LABEL_TAC "dx" (MATCH_MP (el 4 ths) px))) THEN
  USE_THEN "px" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    MODULAR_JNBAR_IN_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  (* the values of j and j_p at x *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jbar (k0:B ring) hq`; `j1:B`] CURVE_PLACE_VALUE_FORM) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jnbar (k0:B ring) hq p`; `j2:B`] CURVE_PLACE_VALUE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jnx") (LABEL_TAC "jnv")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jbx") (LABEL_TAC "jbv")) THEN
  SUBGOAL_THEN `ring_0 (k0:B ring) IN v /\ v SUBSET ring_carrier k0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `~(j1:B = ring_0 k0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pinf" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `p:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pzero") THEN
  CONJ_TAC THENL
   [(* the cusp infinity *)
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tv") (LABEL_TAC "tw"))) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `j2:B`;
      `ring_pow k0 (j1:B) p`] SUBRING_HOMOMORPHISM_QUOTIENT_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
      `laurent_const (k0:B ring)`;
      `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jnbar (k0:B ring) hq p`; `modular_jbar (k0:B ring) hq`;
      `p:num`] CURVE_PLACE_VALUE_QUOTIENT_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rx") (LABEL_TAC "rv")) THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
      `laurent_const (k0:B ring)`;
      `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_div (modular_function_field_bar k0 hq p)
         (modular_jnbar (k0:B ring) hq p)
         (ring_pow (modular_function_field_bar k0 hq p)
            (modular_jbar k0 hq) p)`;
      `ring_div k0 (j2:B) (ring_pow k0 j1 p)`] CURVE_PLACE_VALUE_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dj") THEN
    SUBGOAL_THEN
     `!a. a IN v
          ==> curve_ord (modular_function_field_bar k0 hq p) x
                (ring_sub (modular_function_field_bar k0 hq p)
                   (modular_jbar (k0:B ring) hq) (laurent_const k0 a)) <= &0`
    (LABEL_TAC "cus") THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
        `laurent_const (k0:B ring)`;
        `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `modular_jbar (k0:B ring) hq`; `a:B`] CURVE_PLACE_VALUE_OTHER) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM SET_TAC[]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
      `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
      `x0_function_field (k:A ring) p`;
      `laurent_const (k:A ring) o (red:B->A)`;
      `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r0:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
      `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq p)
                        (laurent_const k0) W}`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `cusp_infty_bar (k0:B ring) hq p`] CURVE_CHART_SP_PLACE_DIFF) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
      `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_div k0 (j2:B) (ring_pow k0 j1 p)`]
     PLACE_SPEC_PRIME_LEVEL_CUSP_INFTY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the cusp 0 *)
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tw") (LABEL_TAC "tv"))) THEN
  SUBGOAL_THEN `~(j2:B = ring_0 k0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((j2:B) IN v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_DIV_BASICS; IN_SUBRING_MUL; IN_SUBRING_POW;
                  RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `j1:B`;
    `ring_pow k0 (j2:B) p`] SUBRING_HOMOMORPHISM_QUOTIENT_NONZERO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq p`;
    `p:num`] CURVE_PLACE_VALUE_QUOTIENT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rx") (LABEL_TAC "rv")) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_div (modular_function_field_bar k0 hq p)
       (modular_jbar (k0:B ring) hq)
       (ring_pow (modular_function_field_bar k0 hq p)
          (modular_jnbar k0 hq p) p)`;
    `ring_div k0 (j1:B) (ring_pow k0 j2 p)`] CURVE_PLACE_VALUE_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dj") THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> curve_ord (modular_function_field_bar k0 hq p) x
              (ring_sub (modular_function_field_bar k0 hq p)
                 (modular_jnbar (k0:B ring) hq p) (laurent_const k0 a)) <= &0`
  (LABEL_TAC "cus") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
      `laurent_const (k0:B ring)`;
      `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jnbar (k0:B ring) hq p`; `a:B`] CURVE_PLACE_VALUE_OTHER) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq p`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
    `x0_function_field (k:A ring) p`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq p)
                      (laurent_const k0) W}`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `cusp_zero_bar (k0:B ring) hq p`] CURVE_CHART_SP_PLACE_DIFF) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `p:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
    `x:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `ring_div k0 (j1:B) (ring_pow k0 j2 p)`]
   PLACE_SPEC_PRIME_LEVEL_CUSP_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0door_kernel_saved_interface;;
type_invention_error := mg_x0door_kernel_saved_tie;;
