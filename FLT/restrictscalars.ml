(* ========================================================================= *)
(* Restriction of scalars: the constant of Library/modules.ml.               *)
(* For a ring homomorphism h from r to s and an s-module                     *)
(* M, restrict_scalars h M is M viewed as an r-module through h. It is       *)
(* defined as the spelled form (FST M,\a. SND M (h a)) used by the work      *)
(* files, so adopting it is one rewrite; the *_ALT theorems fold the other   *)
(* spellings (G,\a. e (h a)), (FST M,\a x. SND M (h a) x) and                *)
(* (G,\a x. e (h a) x). The transfer theorems are the library's pair-form    *)
(* theorems (MODULE_RESTRICT_SCALARS and the like) restated for the constant.*)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 15 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transfer of module structure along the ring homomorphism.                 *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_SCALARS_MODULE = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M
        ==> module r (restrict_scalars h M)`,
  REWRITE_TAC[FORALL_PAIR_THM; restrict_scalars] THEN
  MESON_TAC[MODULE_RESTRICT_SCALARS]);;

let RESTRICT_SCALARS_SUBMODULE = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) n.
        ring_homomorphism(r,s) h /\ submodule s M n
        ==> submodule r (restrict_scalars h M) n`,
  REWRITE_TAC[FORALL_PAIR_THM; restrict_scalars] THEN
  MESON_TAC[SUBMODULE_RESTRICT_SCALARS]);;

(* ------------------------------------------------------------------------- *)
(* Spans and generated submodules.                                           *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_SCALARS_MODULE_SPAN_SUBSET = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) t.
        ring_homomorphism(r,s) h /\ module s M
        ==> module_span r (restrict_scalars h M) t SUBSET module_span s M t`,
  (* Library/modules.ml *)
  ACCEPT_TAC MODULE_SPAN_RESTRICT_SCALARS_SUBSET);;
