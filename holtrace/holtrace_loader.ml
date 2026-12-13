Printf.printf("===== loading holtrace_loader\n");;

(* ========================================================================= *)
(* holtrace_loader.ml: a file loader that runs a hook between two phrases.   *)
(* Loaded in the tracing copy of HOL Light right behind the tracer           *)
(* holtrace_save.ml (a line in hol_lib.ml), it replaces the file loader of   *)
(* hol_loader.ml, so that every file that loads, needs or loadt read from    *)
(* then on (HOL Light's core from nets.ml too) is read as Toploop.use_file   *)
(* reads it, phrase by phrase, and holtrace_cut_check() of the tracer runs   *)
(* behind every phrase: there the trace is flushed, and cut when the open    *)
(* segment has reached its size.                                             *)
(*                                                                           *)
(* holtrace_phrase_hook: the hook (a driver may replace it by its own, which *)
(* should call holtrace_cut_check). holtrace_loader_stop: when set, the      *)
(* loader skips the phrases that are left (to end a trial load early).       *)
(* Lines of the log: @@FB file ..@@ and @@FE file ok=.. ..@@ around every    *)
(* file, with the cpu time, the open segment and the bytes written so far.   *)
(* ========================================================================= *)

let holtrace_phrase_hook = ref holtrace_cut_check;;
let holtrace_loader_stop = ref false;;
let holtrace_files_begun = ref 0;;
let holtrace_files_done = ref 0;;
let holtrace_phrases_done = ref 0;;
let holtrace_loader_depth = ref 0;;

let holtrace_loader (s:string) : bool =
  let ppf = Format.std_formatter in
  incr holtrace_files_begun;
  incr holtrace_loader_depth;
  Printf.printf "@@FB %s cpu=%.1f seg=%d bytes=%d@@\n%!"
    s (Sys.time()) (holtrace_segment()) (holtrace_total_bytes());
  let old_name = !Location.input_name and old_lb = !Location.input_lexbuf in
  let ok =
    (try
       let ic = open_in_bin s in
       let r =
         (try
            let lb = Lexing.from_channel ic in
            Warnings.reset_fatal ();
            Location.init lb s;
            Location.input_name := s;
            Location.input_lexbuf := Some lb;
            let phs = !Toploop.parse_use_file lb in
            List.iter (fun ph ->
                if not !holtrace_loader_stop then begin
                  let ph = Toploop.preprocess_phrase ppf ph in
                  if not (Toploop.execute_phrase true ppf ph) then raise Exit;
                  incr holtrace_phrases_done;
                  !holtrace_phrase_hook ()
                end) phs;
            true
          with
          | Exit -> false
          | Sys.Break -> (Format.fprintf ppf "Interrupted.@."; false)
          | x -> (Location.report_exception ppf x; false)) in
       close_in ic; r
     with x ->
       (Format.fprintf ppf "Exception: %s@." (Printexc.to_string x); false)) in
  Location.input_name := old_name;
  Location.input_lexbuf := old_lb;
  decr holtrace_loader_depth;
  incr holtrace_files_done;
  Printf.printf "@@FE %s ok=%b cpu=%.1f seg=%d bytes=%d rss_kb=%d@@\n%!"
    s ok (Sys.time()) (holtrace_segment()) (holtrace_total_bytes())
    (holtrace_rss_kb());
  ok;;

Hol_loader.file_loader := holtrace_loader;;

Printf.printf("===== finished loading holtrace_loader\n");;
