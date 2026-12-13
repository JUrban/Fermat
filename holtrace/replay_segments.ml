(* ========================================================================= *)
(* replay_segments.ml: the replay of the segments of one traced session      *)
(* through the kernel of HOL Light, in ONE fresh session of the replay copy  *)
(* (HOLTrace's plain install: the kernel files are unchanged, and the        *)
(* restore function is HOLTrace's holtrace_restore.ml, unchanged). The file  *)
(* is read from the file that -init names, behind hol.ml and thm_digest.ml,  *)
(* in an empty working directory: the replay reads no file of the proof.     *)
(*                                                                           *)
(* Before the first restore the expected statement of FERMAT_LAST_THEOREM is *)
(* parsed, in the plain core of HOL Light: its constants are the core's own. *)
(* Then every segment is restored in order by holtrace_restore_worker: NEW   *)
(* AXIOMS ARE FORBIDDEN; new definitions are allowed (the first segment that *)
(* defines a constant or a type creates it; a definition of something that   *)
(* the session has, from HOL Light's core or from an earlier segment, is     *)
(* MATCHED with it by the kernel, or the restore fails); every theorem line  *)
(* is compared with the theorem that the kernel made. An axiom line that is  *)
(* not an axiom of the session is answered by holtrace_link_hook with a      *)
(* theorem that an EARLIER segment names HTL_n and that has exactly the      *)
(* statement of the line; otherwise the restore fails (no axiom is made).    *)
(* After each segment its theorems HTL_1, HTL_2, .. (up to the first missing *)
(* number) are put into the table that the hook reads.                       *)
(* At the end the theorem that the last segment names FERMAT_LAST_THEOREM is *)
(* compared with the expected statement, and the axioms of the session are   *)
(* printed.                                                                  *)
(*                                                                           *)
(* Environment: HT_MANIFEST (the manifest of the tracer: lines SEG k file    *)
(* ..) or HT_TRACES (the files in order, blanks between); HT_FOLLOW=1: the   *)
(* manifest is read as the tracer writes it (the replay runs beside the      *)
(* tracing session and waits for the next closed segment; it gives up when   *)
(* the file HT_STOP exists and the manifest has no line that ends in         *)
(* "last"); HT_THMS: the list that the tracing session wrote (name, digest   *)
(* of the statement, number of hypotheses): every listed theorem must have   *)
(* been restored from the last segment with that statement; HT_LINKS: a file *)
(* that gets a line "k j name" per answered axiom line (segment k, answered  *)
(* by the theorem name of segment j).                                        *)
(* Lines of the log: @@FLT-EXPECTED, @@REPLAY-START, @@RESTORED,             *)
(* @@COMPACTED, @@LINK-FAILED, @@REPLAY-REFUSED, @@FOLLOW-GAVE-UP, @@NAMES,  *)
(* @@NAMES-CHECK, @@NAME-MISSING, @@NAME-DIFFERENT, @@FLT, @@FLTTHM,         *)
(* @@FLT-MISSING, @@AXIOM, @@REPLAY-DONE.                                    *)
(* ========================================================================= *)

Sys.set_signal Sys.sigint Sys.Signal_ignore;;

(* The expected statement, parsed before any trace is read.                  *)
let ht_flt_expected =
 `!(n:num) (x:num) (y:num) (z:num).
      3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
      ==> ~(x EXP n + y EXP n = z EXP n)`;;

(* a printed term or theorem on one line *)
let ht_one_line (s:string) : string =
  String.concat " " (List.filter (fun w -> w <> "")
    (String.split_on_char ' '
       (String.map (fun c -> if c = '\n' then ' ' else c) s)));;
Printf.printf "@@FLT-EXPECTED %s@@\n%!"
  (ht_one_line (string_of_term ht_flt_expected));;

let ht_rss_kb () : int =
  try
    let ic = Stdlib.open_in "/proc/self/status" in
    let r = ref 0 in
    (try
       while !r = 0 do
         let l = Stdlib.input_line ic in
         if String.length l > 6 && String.sub l 0 6 = "VmRSS:" then
           r := Scanf.sscanf l "VmRSS: %d" (fun x -> x)
       done
     with End_of_file -> ());
    Stdlib.close_in ic; !r
  with _ -> 0;;

(* the lines of the manifest so far: file, and whether it is the last one *)
let ht_manifest () : (string * bool) list =
  match Sys.getenv_opt "HT_MANIFEST" with
  | None -> []
  | Some m ->
    if not (Sys.file_exists m) then [] else
    let ic = Stdlib.open_in m in
    let rec go acc =
      match (try Some (Stdlib.input_line ic) with End_of_file -> None) with
      | Some l ->
        let ws = String.split_on_char ' ' l in
        (* a line counts when it is complete (it has its field redecl=) *)
        (match ws with
         | "SEG" :: _ :: f :: _
           when List.exists (fun w ->
                  String.length w > 7 && String.sub w 0 7 = "redecl=") ws ->
           go ((f,List.mem "last" ws) :: acc)
         | _ -> go acc)
      | None -> (Stdlib.close_in ic; List.rev acc) in
    go [];;

(* the segment files in order (without HT_FOLLOW: all known at the start) *)
let ht_segments : string list =
  match Sys.getenv_opt "HT_TRACES" with
  | Some s -> List.filter (fun s -> s <> "") (String.split_on_char ' ' s)
  | None -> List.map fst (ht_manifest ());;

(* a hash of a whole term (Hashtbl.hash looks at the first nodes only) *)
let rec ht_tyhash (ty:hol_type) : int =
  match ty with
  | Tyvar s -> Hashtbl.hash s
  | Tyapp(s,args) ->
    List.fold_left (fun a t -> (37 * a + ht_tyhash t + 1) land max_int)
      (Hashtbl.hash s) args;;

let rec ht_hash (tm:term) : int =
  match tm with
  | Var(s,ty) -> (2 * Hashtbl.hash s + 7 * ht_tyhash ty) land max_int
  | Const(s,ty) -> (2 * Hashtbl.hash s + 11 * ht_tyhash ty + 1) land max_int
  | Comb(f,x) -> (31 * ht_hash f + 17 * ht_hash x + 3) land max_int
  | Abs(v,b) -> (13 * ht_hash b + 19 * ht_hash v + 5) land max_int;;

(* the theorems HTL_n of the segments restored so far: hash of the          *)
(* statement -> theorem, segment, name, used by a later segment             *)
let ht_table : (int, thm * int * string * bool ref) Hashtbl.t =
  Hashtbl.create 100000;;
let ht_cur = ref 0;;
let ht_linked = ref 0;;
let ht_link_failed = ref 0;;
let ht_links_out =
  match Sys.getenv_opt "HT_LINKS" with
  | Some f -> Some (Stdlib.open_out f)
  | None -> None;;

(* The restore prints every matched definition, every answered axiom line    *)
(* and every named theorem, with types and without: while it runs, a term is *)
(* printed as <tm>.                                                          *)
let ht_quiet_printer =
  (fun fmt (_:term) -> Format.pp_print_string fmt "<tm>");;

(* a term in full, on one line of at most 300 characters *)
let ht_short (t:term) : string =
  let quiet =
    (try delete_user_printer "ht_quiet"; true with Failure _ -> false) in
  let s = ht_one_line (string_of_term t) in
  if quiet then install_user_printer ("ht_quiet",ht_quiet_printer);
  if String.length s > 300 then String.sub s 0 300 ^ " .." else s;;

(* the answer to an axiom line that is no axiom of the session *)
holtrace_link_hook := (fun t ->
  match List.find_opt (fun (th,_,_,_) -> hyp th = [] && concl th = t)
          (Hashtbl.find_all ht_table (ht_hash t)) with
  | Some (th,j,name,used) ->
    incr ht_linked; used := true;
    (match ht_links_out with
     | Some oc -> Printf.fprintf oc "%d %d %s\n" !ht_cur j name
     | None -> ());
    Some th
  | None ->
    incr ht_link_failed;
    Printf.printf
      "@@LINK-FAILED seg=%d no theorem HTL_n of an earlier segment states: %s@@\n%!"
      !ht_cur (ht_short t);
    None);;

(* the theorems HTL_1, HTL_2, .. of the segment just restored *)
let ht_collect (k:int) : int =
  let rec go n =
    let name = "HTL_" ^ string_of_int n in
    match (try Some (holtrace_restore_name2thm name)
           with Not_found -> None) with
    | Some th ->
      if hyp th <> [] then
        failwith ("a theorem with hypotheses is named " ^ name);
      Hashtbl.add ht_table (ht_hash (concl th)) (th,k,name,ref false);
      go (n + 1)
    | None -> n - 1 in
  go 1;;

install_user_printer ("ht_quiet",ht_quiet_printer);;

Printf.printf
  "@@REPLAY-START segments=%d cpu=%.1f rss_kb=%d axioms=%d definitions=%d@@\n%!"
  (List.length ht_segments) (Sys.time()) (ht_rss_kb())
  (List.length (axioms())) (List.length (definitions()));;

(* the restore of one segment; false if it is refused *)
let ht_restore (k:int) (f:string) : bool =
  ht_cur := k;
  let l0 = !ht_linked and c0 = Sys.time() and n = ref 0 in
  let ok =
    (try
       holtrace_restore_worker (fun () -> 0.0) false true true [] f;
       n := ht_collect k;
       true
     with e ->
       (Printf.printf "@@REPLAY-REFUSED seg=%d %s: %s@@\n%!"
          k f (Printexc.to_string e);
        false)) in
  if ok then begin
    let n = !n in
    Printf.printf "@@RESTORED seg=%d %s names_HTL=%d axiom_lines_answered=%d"
      k f n (!ht_linked - l0);
    Printf.printf " table=%d axioms=%d definitions=%d typedef_thms=%d"
      (Hashtbl.length ht_table) (List.length (axioms()))
      (List.length (definitions())) (List.length (holtrace_typedef_thms()));
    Printf.printf " cpu=%.1f rss_kb=%d@@\n%!" (Sys.time() -. c0) (ht_rss_kb());
    Gc.compact ();
    Printf.printf "@@COMPACTED seg=%d rss_kb=%d@@\n%!" k (ht_rss_kb())
  end;
  ok;;

(* Segment k: from the list, or with HT_FOLLOW=1 from the manifest as the    *)
(* tracer writes it. The replay waits for the line; the line that ends in    *)
(* "last" is the end; when the file HT_STOP exists (the tracing session has  *)
(* ended) and the manifest has no such line, the replay gives up.            *)
let ht_follow = (Sys.getenv_opt "HT_FOLLOW" = Some "1");;
let ht_stopped () : bool =
  match Sys.getenv_opt "HT_STOP" with
  | Some f -> Sys.file_exists f
  | None -> false;;
let ht_gave_up = ref false;;
let rec ht_get (k:int) : string option =
  if not ht_follow then
    (if k <= List.length ht_segments
     then Some (List.nth ht_segments (k - 1)) else None)
  else begin
    let stopped = ht_stopped () in    (* read before the manifest *)
    let l = ht_manifest () in
    let n = List.length l in
    if n >= k then Some (fst (List.nth l (k - 1)))
    else if n > 0 && snd (List.nth l (n - 1)) then None
    else if stopped then
      (Printf.printf
         "@@FOLLOW-GAVE-UP the tracing session ended without segment %d@@\n%!"
         k;
       ht_gave_up := true; None)
    else (ignore (Sys.command "sleep 20"); ht_get k)
  end;;

let ht_done = ref 0;;
let ht_all_ok =
  let rec go k =
    match ht_get k with
    | None -> not !ht_gave_up
    | Some f ->
      if ht_restore k f then (ht_done := k; go (k + 1)) else false in
  go 1;;

delete_user_printer "ht_quiet";;
(match ht_links_out with Some oc -> Stdlib.close_out oc | None -> ());;

(* how many of the names HTL_n a later segment used *)
let ht_names_used =
  Hashtbl.fold (fun _ (_,_,_,u) n -> if !u then n + 1 else n) ht_table 0;;
Printf.printf "@@NAMES written=%d used_by_a_later_segment=%d"
  (Hashtbl.length ht_table) ht_names_used;;
Printf.printf " axiom_lines_answered=%d link_failed=%d@@\n%!"
  !ht_linked !ht_link_failed;;

(* HT_THMS: the theorems that the tracing session named in the last segment *)
let ht_names_check (file:string) : unit =
  let ic = Stdlib.open_in file in
  let total = ref 0 and same = ref 0 and diff = ref 0 and missing = ref 0 in
  (try
     while true do
       let l = Stdlib.input_line ic in
       match String.split_on_char '\t' l with
       | [n; d; h] ->
         incr total;
         (match (try Some (holtrace_restore_name2thm n)
                 with Not_found -> None) with
          | None ->
            incr missing;
            if !missing <= 5 then Printf.printf "@@NAME-MISSING %s@@\n%!" n
          | Some th ->
            if ht_digest th = d &&
               List.length (hyp th) = Stdlib.int_of_string h
            then incr same
            else begin
              incr diff;
              if !diff <= 5 then Printf.printf "@@NAME-DIFFERENT %s@@\n%!" n
            end)
       | _ -> ()
     done
   with End_of_file -> ());
  Stdlib.close_in ic;
  Printf.printf "@@NAMES-CHECK listed=%d same=%d different=%d missing=%d@@\n%!"
    !total !same !diff !missing;;
(match Sys.getenv_opt "HT_THMS" with
 | Some f when ht_all_ok && Sys.file_exists f -> ht_names_check f
 | _ -> ());;

(* the top theorem against the expected statement *)
if ht_all_ok then
  (match (try Some (holtrace_restore_name2thm "FERMAT_LAST_THEOREM")
          with Not_found -> None) with
   | Some th ->
     Printf.printf
       "@@FLT hypotheses=%d statement_equal=%b statement_aconv=%b@@\n%!"
       (List.length (hyp th)) (concl th = ht_flt_expected)
       (aconv (concl th) ht_flt_expected);
     Printf.printf "@@FLTTHM %s@@\n%!" (ht_one_line (string_of_thm th))
   | None ->
     Printf.printf
       "@@FLT-MISSING the last segment names no FERMAT_LAST_THEOREM@@\n%!");;

(* the axioms of the session *)
List.iter (fun th ->
    Printf.printf "@@AXIOM %s@@\n%!"
      (ht_one_line (string_of_term (concl th)))) (axioms());;
Printf.printf "@@REPLAY-DONE ok=%b segments=%d axioms=%d definitions=%d"
  ht_all_ok !ht_done (List.length (axioms())) (List.length (definitions()));;
Printf.printf " typedef_thms=%d cpu=%.1f rss_kb=%d@@\n%!"
  (List.length (holtrace_typedef_thms())) (Sys.time()) (ht_rss_kb());;
