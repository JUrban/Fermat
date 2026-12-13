(* ========================================================================= *)
(* thm_digest.ml: a digest of the statement of a theorem (its hypotheses in  *)
(* the kernel's order and its conclusion, written out with every name and    *)
(* every type). It uses the destructors of the kernel only, so it gives the  *)
(* same value in the tracing copy of HOL Light and in the plain one. The     *)
(* tracing session writes the digests of the theorems that it names in the   *)
(* last segment, and the replay compares the restored theorems with them.    *)
(* ========================================================================= *)

let ht_digest : thm -> string =
  let is_vartype = is_vartype and dest_vartype = dest_vartype
  and dest_type = dest_type and is_var = is_var and dest_var = dest_var
  and is_const = is_const and dest_const = dest_const and is_comb = is_comb
  and dest_comb = dest_comb and dest_abs = dest_abs and hyp = hyp
  and concl = concl in
  let canon (tm:term) : string =
    let b = Stdlib.Buffer.create 4096 in
    let add_c = Stdlib.Buffer.add_char b
    and add_s = Stdlib.Buffer.add_string b in
    let rec ty t =
      if is_vartype t then (add_c '\''; add_s (dest_vartype t); add_c ' ')
      else begin
        let s,args = dest_type t in
        add_c '['; add_s s; add_c ' '; Stdlib.List.iter ty args; add_c ']'
      end in
    let rec go t =
      if is_var t then
        (let s,t' = dest_var t in add_c 'v'; add_s s; add_c ':'; ty t')
      else if is_const t then
        (let s,t' = dest_const t in add_c 'c'; add_s s; add_c ':'; ty t')
      else if is_comb t then
        (let f,x = dest_comb t in add_c '('; go f; go x; add_c ')')
      else
        (let v,bod = dest_abs t in add_c '\\'; go v; go bod) in
    go tm; Stdlib.Buffer.contents b in
  fun th ->
    Stdlib.Digest.to_hex (Stdlib.Digest.string
      (Stdlib.String.concat "|" (Stdlib.List.map canon (hyp th)) ^
       "|-" ^ canon (concl th)));;
