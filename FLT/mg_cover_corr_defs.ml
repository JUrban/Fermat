(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: MORPHISMS OF COVERINGS AND  *)
(* CORRESPONDENCES. VOCABULARY.                                              *)
(*                                                                           *)
(* The vocabulary of FLT/mg_cover_defs.ml (a function field l over an        *)
(* algebraically closed valued field k with a covering of its places by two  *)
(* component charts and m annuli) is extended by the notions that speak of   *)
(* TWO function fields: a finite extension l' of l by an embedding al, with  *)
(* coverings on both that al respects. Nothing here is special to modular    *)
(* curves. The theorems are in FLT/mg_cover_corr.ml.                         *)
(*                                                                           *)
(* THE RESTRICTION OF A PLACE. A place P of l' restricts along al to the     *)
(* place {x | x IN ring_carrier l /\ al x IN P} of l (FLT/                   *)
(* curverestrict.ml): the map of the curves on points. Functions go the      *)
(* other way, f to al f. The same for the residue curves: a place y of fb'   *)
(* restricts along ph to {c | c IN ring_carrier fb /\ ph c IN y}.            *)
(*                                                                           *)
(* A MORPHISM OF CHARTS.                                                     *)
(*   component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')       *)
(*     (al,ph)                                                               *)
(* (w,r) (dom,pm) is a chart of l with residue curve fb, (w',r') (dom',pm')  *)
(* a chart of l' with residue curve fb', al maps l to l' and ph maps fb to   *)
(* fb':                                                                      *)
(*  - al maps the integers w into w' and the residue of al f is ph of the    *)
(*    residue of f;                                                          *)
(*  - the restriction of a place of dom' lies in dom, and its image under    *)
(*    the place map pm is the restriction along ph of the image under pm'.   *)
(* Nothing is asked of the nodes of the charts; no base field occurs.        *)
(*                                                                           *)
(* A MORPHISM OF COVERINGS.                                                  *)
(*   curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1) (w2,r2)          *)
(*     (dom2,pm2) m adom (xs,xt)                                             *)
(*     l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2') m' adom'      *)
(*     (xs',xt') (ph1,ph2,pe) (al,tg)                                        *)
(* (the data of a covering of l, then those of a covering of l', then the    *)
(* maps). al is a FINITE extension of l by l', over the ring automorphism tg *)
(* of k (al (h c) = h' (tg c); tg = I for a map of curves over k), and tg    *)
(* keeps the absolute value; ph1 and ph2 are finite extensions of the        *)
(* residue curve fb by fb'; (al,ph1) is a morphism of the first charts and   *)
(* (al,ph2) one of the second charts; pe maps the crossings e < m' of l' to  *)
(* crossings of l, the restriction of a place of the annulus e lies in the   *)
(* annulus pe e, and the two nodes of the crossing pe e are the restrictions *)
(* (along ph1 and ph2) of the nodes of the crossing e.                       *)
(* TWO residue maps, as for an automorphism (FLT/                            *)
(* mg_cover_group_defs.ml): each chart has its own identification of its     *)
(* residue field with the residue curve. The depth is NOT a clause, and the  *)
(* annulus parameters and the widths do not occur. The clauses do not        *)
(* contain the coverings themselves: the theorems name them beside the       *)
(* predicate.                                                                *)
(* AN AUTOMORPHISM (sg,tg) of a covering that keeps the charts               *)
(* (curve_cover_automorphism with the flag F) is a morphism of the covering  *)
(* to itself with al = sg, BY A THEOREM (CURVE_COVER_AUTOMORPHISM_MORPHISM   *)
(* of FLT/mg_cover_corr.ml), NOT BY UNFOLDING: the automorphism              *)
(* predicate speaks of the images IMAGE sg P, a morphism must speak of the   *)
(* restrictions (over a place of l there are many places of l'), and the     *)
(* map of the crossings of the morphism is the inverse of that of the        *)
(* automorphism. An automorphism that swaps the charts is to be read as a    *)
(* map to the covering with the two charts exchanged, which is a covering    *)
(* (CURVE_TWO_COMPONENT_COVERING_EXCHANGE).                                  *)
(* THE CLAUSES ON THE RESIDUE MAPS. That ph1 and ph2 are finite and, in a    *)
(* correspondence, the fundamental identity of ph1 and ph2 are asked, not    *)
(* derived. (By the local law of FLT/mg_cover_corr.ml and the                *)
(* fundamental identity of al, the ramification indices over a place of fb   *)
(* off the nodes of a chart add up to [l':l]: there the fundamental          *)
(* identity of the residue map says that fb' has the degree [l':l] over      *)
(* fb.)                                                                      *)
(*                                                                           *)
(* THE TWO INPUTS OF THE MAPS ON CLASSES, as the theorems of FLT/            *)
(* curvepushpull.ml ask them of an extension j of l by l' over k:            *)
(*  curve_fundamental_identity (k,l,l') h j   for every place of l the sum   *)
(*     of e * deg over the places of l' above it is [l':l] * deg (the        *)
(*     hypothesis of CURVE_PIC0_PULLBACK; CURVE_FUNDAMENTAL_IDENTITY_DEGREE  *)
(*     proves it for a finite separable extension).                          *)
(*  curve_pushforward_principal (k,l,l') h j   principal divisors of l' push *)
(*     forward to principal divisors of l (the hypothesis of                 *)
(*     CURVE_PIC0_PUSHFORWARD: the norm formula).                            *)
(*                                                                           *)
(* A CORRESPONDENCE OF COVERINGS.                                            *)
(*   curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)    *)
(*     (w2,r2) (dom2,pm2) m adom (xs,xt)                                     *)
(*     l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2') m' adom'      *)
(*     (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)                        *)
(* Two embeddings al, be of l into l' (the two degeneracy maps of a Hecke    *)
(* correspondence), both morphisms of the coverings over the same tg, with   *)
(* residue maps ph1, ph2 and ps1, ps2 and maps pe and pf of the crossings;   *)
(* and the inputs of the maps on classes: the fundamental identity for al    *)
(* and for ph1, ph2 (along which one pulls back) and the push forward of     *)
(* principal divisors for be and for ps1, ps2 (along which one pushes        *)
(* forward). The correspondence acts on divisors of l by the push forward    *)
(* along be of the pull back along al, on the divisors of the residue curve  *)
(* by the push forward along ps1 (ps2) of the pull back along ph1 (ph2).     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_corr_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := true;;

let mg_cover_corr_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A morphism of charts: the integers with their residues, and the places    *)
(* of the domain with the place maps.                                        *)
(* ------------------------------------------------------------------------- *)

let component_chart_morphism = new_definition
 `component_chart_morphism (l:B ring,fb:C ring)
        (w:B->bool,r:B->C)
        (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
        (w':D->bool,r':D->E)
        (dom':(D->bool)->bool,pm':(D->bool)->(E->bool))
        (al:B->D,ph:C->E) <=>
        (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
        (!P. P IN dom'
             ==> {x | x IN ring_carrier l /\ al x IN P} IN dom /\
                 pm {x | x IN ring_carrier l /\ al x IN P} =
                 {c | c IN ring_carrier fb /\ ph c IN pm' P})`;;

(* ------------------------------------------------------------------------- *)
(* A morphism of coverings: al over tg, the residue maps ph1 and ph2 of the  *)
(* two charts, the map pe of the crossings.                                  *)
(* ------------------------------------------------------------------------- *)

let curve_cover_morphism = new_definition
 `curve_cover_morphism (k:A ring,l:B ring) (h:A->B) (abv:A->real)
        (fb:C ring)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool)
        (xs:num->C->bool,xt:num->C->bool)
        (l':D ring) (h':A->D) (fb':E ring)
        (w1':D->bool,r1':D->E)
        (dom1':(D->bool)->bool,pm1':(D->bool)->(E->bool))
        (w2':D->bool,r2':D->E)
        (dom2':(D->bool)->bool,pm2':(D->bool)->(E->bool))
        (m':num) (adom':num->(D->bool)->bool)
        (xs':num->E->bool,xt':num->E->bool)
        (ph1:C->E,ph2:C->E,pe:num->num)
        (al:B->D,tg:A->A) <=>
        finite_extension (l,l') al /\ ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
        (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
        finite_extension (fb,fb') ph1 /\ finite_extension (fb,fb') ph2 /\
        component_chart_morphism (l,fb) (w1,r1) (dom1,pm1)
          (w1',r1') (dom1',pm1') (al,ph1) /\
        component_chart_morphism (l,fb) (w2,r2) (dom2,pm2)
          (w2',r2') (dom2',pm2') (al,ph2) /\
        (!e. e < m' ==> pe e < m) /\
        (!e P. e < m' /\ P IN adom' e
               ==> {x | x IN ring_carrier l /\ al x IN P} IN adom (pe e)) /\
        (!e. e < m'
             ==> xs (pe e) = {c | c IN ring_carrier fb /\ ph1 c IN xs' e} /\
                 xt (pe e) = {c | c IN ring_carrier fb /\ ph2 c IN xt' e})`;;

(* ------------------------------------------------------------------------- *)
(* The two inputs of the maps on classes along an extension j of l by l'.    *)
(* ------------------------------------------------------------------------- *)

let curve_fundamental_identity = new_definition
 `curve_fundamental_identity (k:A ring,l:B ring,l':C ring)
        (h:A->B) (j:B->C) <=>
        !v. curve_place (k,l) h v
            ==> nsum {w | curve_place (k,l') (j o h) w /\
                          !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                     (\w. ramification_index
                           (subring_generated l v,subring_generated l' w) j
                           {y | y IN w /\
                                (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                          curve_place_degree (k,l') (j o h) w) =
                extension_degree (l,l') j * curve_place_degree (k,l) h v`;;

let curve_pushforward_principal = new_definition
 `curve_pushforward_principal (k:A ring,l:B ring,l':C ring)
        (h:A->B) (j:B->C) <=>
        !d. d IN curve_principal_divisors (k,l') (j o h)
            ==> curve_divisor_pushforward (l,l') j d IN
                curve_principal_divisors (k,l) h`;;

(* ------------------------------------------------------------------------- *)
(* A correspondence of coverings: two morphisms over one tg, with the        *)
(* inputs of the maps on the classes of l and of the residue curve.          *)
(* ------------------------------------------------------------------------- *)

let curve_cover_correspondence = new_definition
 `curve_cover_correspondence (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool)
        (xs:num->C->bool,xt:num->C->bool)
        (l':D ring) (h':A->D) (fb':E ring)
        (w1':D->bool,r1':D->E)
        (dom1':(D->bool)->bool,pm1':(D->bool)->(E->bool))
        (w2':D->bool,r2':D->E)
        (dom2':(D->bool)->bool,pm2':(D->bool)->(E->bool))
        (m':num) (adom':num->(D->bool)->bool)
        (xs':num->E->bool,xt':num->E->bool)
        (ph1:C->E,ph2:C->E,pe:num->num)
        (ps1:C->E,ps2:C->E,pf:num->num)
        (al:B->D,be:B->D,tg:A->A) <=>
        curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
          (w2,r2) (dom2,pm2) m adom (xs,xt)
          l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
          m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
        curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
          (w2,r2) (dom2,pm2) m adom (xs,xt)
          l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
          m' adom' (xs',xt') (ps1,ps2,pf) (be,tg) /\
        curve_fundamental_identity (k,l,l') h al /\
        curve_pushforward_principal (k,l,l') h be /\
        curve_fundamental_identity
          (subfield_generated fb (IMAGE s v),fb,fb') I ph1 /\
        curve_fundamental_identity
          (subfield_generated fb (IMAGE s v),fb,fb') I ph2 /\
        curve_pushforward_principal
          (subfield_generated fb (IMAGE s v),fb,fb') I ps1 /\
        curve_pushforward_principal
          (subfield_generated fb (IMAGE s v),fb,fb') I ps2`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the clauses of a morphism of coverings by name.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_BASE = prove
 (`!k l (h:A->B) abv (fb:C ring) w1 r1 dom1 pm1 w2 r2 dom2 pm2 m adom
    xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2' dom2'
    pm2' m' adom' xs' xt' ph1 ph2 pe al tg.
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> finite_extension (l,l') al /\ ring_automorphism k tg /\
         (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
         (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
         finite_extension (fb,fb') ph1 /\ finite_extension (fb,fb') ph2`,
  REWRITE_TAC[curve_cover_morphism] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_MORPHISM_CHARTS = prove
 (`!k l (h:A->B) abv (fb:C ring) w1 r1 dom1 pm1 w2 r2 dom2 pm2 m adom
    xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2' dom2'
    pm2' m' adom' xs' xt' ph1 ph2 pe al tg.
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> component_chart_morphism (l,fb) (w1,r1) (dom1,pm1)
           (w1',r1') (dom1',pm1') (al,ph1) /\
         component_chart_morphism (l,fb) (w2,r2) (dom2,pm2)
           (w2',r2') (dom2',pm2') (al,ph2)`,
  REWRITE_TAC[curve_cover_morphism] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_MORPHISM_CROSSINGS = prove
 (`!k l (h:A->B) abv (fb:C ring) w1 r1 dom1 pm1 w2 r2 dom2 pm2 m adom
    xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2' dom2'
    pm2' m' adom' xs' xt' ph1 ph2 pe al tg.
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> (!e. e < m' ==> pe e < m) /\
         (!e P. e < m' /\ P IN adom' e
                ==> {x | x IN ring_carrier l /\ al x IN P} IN
                    adom (pe e)) /\
         (!e. e < m'
              ==> xs (pe e) =
                  {c | c IN ring_carrier fb /\ ph1 c IN xs' e} /\
                  xt (pe e) =
                  {c | c IN ring_carrier fb /\ ph2 c IN xt' e})`,
  REWRITE_TAC[curve_cover_morphism] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the parts of a correspondence of coverings by name.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_MORPHISMS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2'
    dom2' pm2' m' adom' xs' xt' ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
           (w2,r2) (dom2,pm2) m adom (xs,xt)
           l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
           m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
         curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
           (w2,r2) (dom2,pm2) m adom (xs,xt)
           l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
           m' adom' (xs',xt') (ps1,ps2,pf) (be,tg)`,
  REWRITE_TAC[curve_cover_correspondence] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_CORRESPONDENCE_INPUTS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2'
    dom2' pm2' m' adom' xs' xt' ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> curve_fundamental_identity (k,l,l') h al /\
         curve_pushforward_principal (k,l,l') h be /\
         curve_fundamental_identity
           (subfield_generated fb (IMAGE s v),fb,fb') I ph1 /\
         curve_fundamental_identity
           (subfield_generated fb (IMAGE s v),fb,fb') I ph2 /\
         curve_pushforward_principal
           (subfield_generated fb (IMAGE s v),fb,fb') I ps1 /\
         curve_pushforward_principal
           (subfield_generated fb (IMAGE s v),fb,fb') I ps2`,
  REWRITE_TAC[curve_cover_correspondence] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the fundamental identity of a finite separable extension.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j
        ==> curve_fundamental_identity (k,l,l') h j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_fundamental_identity] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_DEGREE THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_cover_corr_defs_saved_interface;;
type_invention_error := mg_cover_corr_defs_saved_tie;;
