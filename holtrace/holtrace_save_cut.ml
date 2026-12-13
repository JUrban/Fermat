Printf.printf("===== loading holtrace_save (variant with cuts)\n");;

(* ========================================================================= *)
(* holtrace_save_cut.ml: the tracer holtrace_save.ml of HOLTrace 20261122    *)
(* (D. J. Bernstein, https://holtrace.cr.yp.to; the HOLTrace package is in   *)
(* the public domain), changed so that it can CUT the trace of one session   *)
(* into segments. It takes the place of holtrace_save.ml in the tracing copy *)
(* of HOL Light (same module name, same interface plus the functions of the  *)
(* cut) and is written so that HOLTrace's installer (install+hashtt)         *)
(* rewrites it as it rewrites the original. The encoding of the lines, the   *)
(* compression of the numbers and the order of the lines of an inference are *)
(* the original's: without a cut this file writes, byte for byte, the trace  *)
(* that the original writes (checked on HOL Light's core). The tracer is not *)
(* trusted: every segment is judged by holtrace-verify and by the replay     *)
(* through the kernel.                                                       *)
(*                                                                           *)
(* WHY. The original keeps every type, term and theorem of the session in    *)
(* its tables until the session ends, and so do the readers of a trace: the  *)
(* memory grows with the trace. A cut closes the file, opens the next and    *)
(* empties the tables; every segment is a HOLTrace file of its own.          *)
(*                                                                           *)
(* USE. HOLTRACE_SAVE=P and HOLTRACE_CUT_MB=n in the environment: the        *)
(* segments are P.0001.50, P.0002.50, ..; holtrace_cut_check() (called       *)
(* between two phrases by the loader holtrace_loader.ml) cuts when the open  *)
(* segment has n MB (n = 0: only by a call of holtrace_cut()). Without       *)
(* HOLTRACE_CUT_MB: one trace in the file P, as the original writes it. One  *)
(* line per closed segment goes to P.manifest.                               *)
(* HOLTRACE_CUT_HARD_MB=m (optional): a segment that reaches m MB is cut at  *)
(* once, at the entry of a rule inside a phrase (for a phrase that writes    *)
(* more than a segment should hold); the survivors are found the same way.   *)
(*                                                                           *)
(* WHAT IS CHANGED, AND WHY.                                                 *)
(* (1) Behind a cut a type or term is written again when it is met: the      *)
(*     numbers of a HOLTrace file count from its own start.                  *)
(* (2) A constant or type is DEFINED again (lines C; X + A + D) before its   *)
(*     first use in a segment, from a table of the session's definitions     *)
(*     that this file keeps: a checker of one file knows that file only.     *)
(* (3) A theorem of an earlier segment that an inference uses enters as an   *)
(*     axiom line (X) with its statement. For a reader of all segments to    *)
(*     answer that line, every theorem of a segment that is ALIVE at its cut *)
(*     (a weak array and a full major collection tell) is named HTL_1,       *)
(*     HTL_2, .. before the file is closed; a closed file is final.          *)
(* (4) An axiom line has no hypotheses. A theorem a1, .., an |- c that is    *)
(*     alive at the cut is named in its discharged form                      *)
(*       D(a1, D(a2, .. D(an, c))),                                          *)
(*       D(a, c) = (((\f. f a c) = (\f. f TT TT)) = a),                      *)
(*       TT = ((\x:bool. x) = (\x:bool. x)),                                 *)
(*     and enters a later segment as the axiom line of that form, which is   *)
(*     undischarged there. Both derivations use the ten primitive rules only *)
(*     (no defined constant), so a cut may fall anywhere, also inside the    *)
(*     files that define the logical constants.                              *)
(* (5) A rule returns the TABLE'S object when its result is already known    *)
(*     (the original returns the new object), so that a theorem that is      *)
(*     alive in the session is one that the table holds: (3) rests on it.    *)
(* (6) The output is flushed between phrases, not after every line, and the  *)
(*     time of the lookups is not measured (speed).                          *)
(* (7) A failure of the tracer itself ends the process (line                 *)
(*     @@HOLTRACE-FATAL, exit 3) instead of raising an exception that a      *)
(*     tactic could catch.                                                   *)
(* (8) A theorem that is given a name need not be in the table: it is        *)
(*     entered then (the original fails).                                    *)
(* Needs OCaml >= 5.2 (Dynarray.set, Dynarray.reset, Weak).                  *)
(* ========================================================================= *)

module Holtrace_save: sig

  val REFL: term -> thm
  val TRANS: thm -> thm -> thm
  val MK_COMB: thm * thm -> thm
  val ABS: term -> thm -> thm
  val BETA: term -> thm
  val ASSUME: term -> thm
  val EQ_MP: thm -> thm -> thm
  val DEDUCT_ANTISYM_RULE: thm -> thm -> thm
  val INST_TYPE: (hol_type * hol_type) list -> thm -> thm
  val INST: (term * term) list -> thm -> thm

  val new_axiom: term -> thm
  val new_basic_definition: term -> thm
  val new_basic_type_definition: string -> string * string -> thm -> thm * thm

  val holtrace_nameonethm: string * thm -> unit
  val holtrace_namethm: (string * thm) list -> unit

  val holtrace_stop: unit -> unit

  val holtrace_typedef_thms: unit -> thm list

  (* the cut *)
  val holtrace_cut: unit -> bool            (* cut now; false if not done *)
  val holtrace_cut_check: unit -> unit      (* flush; cut at the limit *)
  val holtrace_cut_limit: int ref           (* bytes; 0 = no cut by size *)
  val holtrace_segment: unit -> int         (* number of the open segment *)
  val holtrace_segment_bytes: unit -> int   (* bytes of the open segment *)
  val holtrace_total_bytes: unit -> int     (* bytes of all segments *)
  val holtrace_rss_kb: unit -> int          (* resident size of the process *)

end = struct

  let orig_REFL = REFL
  let orig_TRANS = TRANS
  let orig_MK_COMB = MK_COMB
  let orig_ABS = ABS
  let orig_BETA = BETA
  let orig_ASSUME = ASSUME
  let orig_EQ_MP = EQ_MP
  let orig_DEDUCT_ANTISYM_RULE = DEDUCT_ANTISYM_RULE
  let orig_INST_TYPE = INST_TYPE
  let orig_INST = INST

  let orig_new_axiom = new_axiom
  let orig_new_basic_definition = new_basic_definition
  let orig_new_basic_type_definition = new_basic_type_definition

  (* ===== environment, files *)

  let envvar = Sys.getenv_opt("HOLTRACE_SAVE")
  let enabled = Option.is_some envvar
  let prefix = match envvar with Some s -> s | None -> ""
  let cutvar = Sys.getenv_opt("HOLTRACE_CUT_MB")
  let segmented = enabled && Option.is_some cutvar
  let holtrace_cut_limit =
    ref (match cutvar with
         | Some s -> (try 1000000 * int_of_string s with Failure _ -> 0)
         | None -> 0)
  let compact_at_cut = (Sys.getenv_opt("HOLTRACE_CUT_COMPACT") <> Some "0")

  let seg = ref 1
  let segfile k =
    if segmented then Printf.sprintf "%s.%04d.50" prefix k else prefix
  let fd = ref (if enabled then open_out_bin (segfile 1) else stdout)

  let tracing = ref enabled   (* false after holtrace_stop *)
  let quiet = ref false       (* true while the tracer runs untraced rules *)
  let pending = ref false     (* true between an inference and its theorem *)
  let seg_bytes = ref 0       (* bytes of the open segment *)
  let closed_bytes = ref 0    (* bytes of the closed segments *)

  (* HOLTRACE_CUT_HARD_MB=m: a segment that reaches m MB is cut at once, at  *)
  (* the entry of a rule, INSIDE a phrase (for a phrase that writes more     *)
  (* than a segment should hold). Not while the tracer itself derives: then  *)
  (* a rule that waits for its inference line holds numbers of the segment.  *)
  let hard_limit =
    if not segmented then max_int else
    match Sys.getenv_opt("HOLTRACE_CUT_HARD_MB") with
    | Some s ->
      (try let m = int_of_string s in if m > 0 then 1000000 * m else max_int
       with Failure _ -> max_int)
    | None -> max_int
  let hard_next = ref hard_limit       (* the size at which to try *)
  let hard_cut = ref (fun () -> ())    (* set below, behind the cut *)
  let deriving = ref 0                 (* > 0 while the tracer undischarges *)
  let in_cut = ref false               (* true while a cut is being made *)

  let trace_char c = output_char !fd c; incr seg_bytes

  let trace_string s =
    output_string !fd s; seg_bytes := !seg_bytes + String.length s

  (* ===== holtrace encoding (as in the original) *)

  let rec base32 n =
    if n < 0 then "-" ^ (base32(-n))
    else if n == 0 then ""
    else
      let d = n mod 32 in
      let c = Char.chr(d + (if d < 10 then 48 else 55)) in
      base32(n/32) ^ String.make 1 c

  let is_base32char c =
    (c >= '0' && c <= '9') || (c >= 'A' && c <= 'V')

  let simpleencode n =
    match n with
    | -1 -> "!"
    | -2 -> "@"
    | -3 -> "#"
    | -4 -> "$"
    | -5 -> "%"
    | -6 -> "^"
    | -7 -> "&"
    | -8 -> "*"
    | -9 -> "("
    | -10 -> ")"
    | 0 -> "0"
    | _ -> base32 n

  let rec base32_len n =
    if n < 0 then 1 + base32_len(-n)
    else if n == 0 then 0
    else 1 + base32_len(n/32)

  let simpleencode_len n =
    if n >= -10 && n <= 9 then 1
    else base32_len n

  let is_printablenospaces s =
    String.for_all (fun c -> c > ' ' && c <= '~') s

  let need_version = ref true

  (* one line of the open segment (not flushed: holtrace_cut_check flushes) *)
  let trace tag idlist s =
    if not(is_printablenospaces s) then
      failwith "bad name"
    else begin
      if !need_version then begin
        trace_string "HOLTrace 1\n";
        need_version := false
      end;
      trace_char tag;
      let idlist = map simpleencode idlist in
      let args =
        if String.length s = 0 then idlist
        else idlist@[s]
      in
      let lastbyte = ref ' ' in
      let doit s = (
        (* s is nonempty now *)
        let firstbyte = s.[0] in
        if is_base32char !lastbyte && (is_base32char firstbyte || (firstbyte == ' '))
        then trace_char ' ';
        trace_string s;
        lastbyte := s.[String.length s - 1]
      ) in
      List.iter doit args;
      trace_char '\n'
    end

  let compress reference id =
    if id < 0 then failwith "internal bug, negative integer" else
    let y = id-reference in
    if y >= 0 then id else
    if y >= -10 then y else
    if -y >= id then id else
    if -32*y <= id then y else
    if simpleencode_len y <= simpleencode_len id then y else id

  (* ===== the tables of the open segment (emptied by a cut) *)

  let some_type = bool_ty
  let id2type = Dynarray.make 0 some_type
  let type2id = Hashtbl.create 16384

  let some_constant = mk_const("=",[])
  let id2term = Dynarray.make 0 some_constant
  let term2id = Hashtbl.create 16384

  let some_thm = orig_REFL some_constant
  let id2thm = Dynarray.make 0 some_thm
  let thm2id = Hashtbl.create 16384

  let typeid2compress id = compress (Dynarray.length id2type) id
  let termid2compress id = compress (Dynarray.length id2term) id
  let thmid2compress id = compress (Dynarray.length id2thm) id

  (* theorems of the open segment that need no name at its cut: imported     *)
  (* ones and the results of definitions (a later segment defines again)     *)
  let noname = (Hashtbl.create 1000 : (int,unit) Hashtbl.t)

  (* names of constants and types that the open segment has defined          *)
  let declared_consts = (Hashtbl.create 1000 : (string,unit) Hashtbl.t)
  let declared_tys = (Hashtbl.create 100 : (string,unit) Hashtbl.t)

  let reset_declared() =
    Hashtbl.reset declared_consts;
    Hashtbl.reset declared_tys;
    List.iter (fun s -> Hashtbl.replace declared_consts s ()) ["=";"@"];
    List.iter (fun s -> Hashtbl.replace declared_tys s ()) ["bool";"fun";"ind"]

  let _ = reset_declared()

  (* ===== the definitions of the session (kept over the cuts) *)

  (* constant -> the term given to new_basic_definition, its theorem *)
  let constdefs = (Hashtbl.create 1000 : (string,term * thm) Hashtbl.t)
  (* type -> abs name, rep name, inhabitation theorem, the two theorems *)
  let tydefs =
    (Hashtbl.create 100 : (string,string * string * thm * thm * thm) Hashtbl.t)
  (* abs or rep constant -> its type *)
  let absrep2ty = (Hashtbl.create 100 : (string,string) Hashtbl.t)

  (* ===== counters of the open segment *)

  let n_decl = ref 0         (* definitions again + imports: a clock *)
  let n_inf = ref 0          (* inference lines of the session's own rules *)
  let n_import = ref 0       (* theorems of earlier segments entered by X *)
  let n_import_hyp = ref 0   (* .. of them with hypotheses (undischarged) *)
  let n_redecl = ref 0       (* constants and types defined again *)

  let reset_counters() =
    n_decl := 0; n_inf := 0; n_import := 0; n_import_hyp := 0; n_redecl := 0

  (* set below, behind the rules: the import of a theorem with hypotheses *)
  let import_hyp =
    ref (fun (th:thm) -> (failwith "holtrace_save: import_hyp" : thm * int))

  let add_type ty =
    let id = Dynarray.length id2type in
    Dynarray.add_last id2type ty;
    Hashtbl.add type2id ty id;
    ty,id

  let add_term tm =
    let id = Dynarray.length id2term in
    Dynarray.add_last id2term tm;
    Hashtbl.add term2id tm id;
    tm,id

  (* a failure of the tracer itself must not look like the failure of a rule *)
  (* (a tactic would catch it and go on): the process ends                   *)
  let fatal s =
    Printf.printf "\n@@HOLTRACE-FATAL %s (segment %d, %d bytes)@@\n%!"
      s !seg !seg_bytes;
    (try close_out !fd with _ -> ());
    exit 3

  let between() =
    if !pending then
      fatal "a definition or an import is needed between an inference and its theorem"

  (* ===== types, terms and theorems of the open segment: the table's object *)
  (* and its number; what is new is written                                  *)

  let rec dedup_type ty =
    try let id = Hashtbl.find type2id ty in Dynarray.get id2type id,id
    with Not_found -> begin
      match ty with
      | Tyvar name ->
        trace 'a' [] name; add_type ty
      | Tyapp(name,args) ->
        if not (Hashtbl.mem declared_tys name) then begin
          declare_type name; dedup_type ty
        end else begin
          let d0 = !n_decl in
          let ids = map (fun a -> snd(dedup_type a)) args in
          if !n_decl <> d0 && Hashtbl.mem type2id ty then dedup_type ty
          else begin
            trace 'b' ((length ids)::(map typeid2compress ids)) name;
            add_type ty
          end
        end
    end

  and term_is_new d0 tm = (!n_decl = d0) || not (Hashtbl.mem term2id tm)

  and dedup_term tm =
    try let id = Hashtbl.find term2id tm in Dynarray.get id2term id,id
    with Not_found -> begin
      let d0 = !n_decl in
      match tm with
      | Const(s,ty) ->
        if not (Hashtbl.mem declared_consts s) then begin
          declare_const s; dedup_term tm
        end else begin
          let _,tyid = dedup_type ty in
          if term_is_new d0 tm then begin
            trace 'c' [typeid2compress tyid] s; add_term tm
          end else dedup_term tm
        end
      | Var(s,ty) ->
        let _,tyid = dedup_type ty in
        if term_is_new d0 tm then begin
          trace 'd' [typeid2compress tyid] s; add_term tm
        end else dedup_term tm
      | Comb(f,x) ->
        let _,fid = dedup_term f in
        let _,xid = dedup_term x in
        let _,tyid = dedup_type(type_of tm) in
        if term_is_new d0 tm then begin
          trace 'e' [typeid2compress tyid;termid2compress fid;termid2compress xid] "";
          add_term tm
        end else dedup_term tm
      | Abs(v,b) ->
        let _,vid = dedup_term v in
        let _,bid = dedup_term b in
        let _,tyid = dedup_type(type_of tm) in
        if term_is_new d0 tm then begin
          trace 'f' [typeid2compress tyid;termid2compress vid;termid2compress bid] "";
          add_term tm
        end else dedup_term tm
    end

  (* a constant met for the first time in the open segment: its definition  *)
  (* line again (the replay matches it with the session's definition)       *)
  and declare_const s =
    Hashtbl.replace declared_consts s ();
    if Hashtbl.mem constdefs s then begin
      between();
      let tm,th = Hashtbl.find constdefs s in
      let _,tmid = dedup_term tm in
      trace 'C' [termid2compress tmid] s;
      pending := true; incr n_decl; incr n_redecl;
      Hashtbl.replace noname (thm_line th) ()
    end else if Hashtbl.mem absrep2ty s then begin
      let tyname = Hashtbl.find absrep2ty s in
      if not (Hashtbl.mem declared_tys tyname) then declare_type tyname
    end

  (* a type met for the first time in the open segment: its inhabitation    *)
  (* theorem (imported if it is of an earlier segment), then A and D again  *)
  and declare_type name =
    if Hashtbl.mem tydefs name then begin
      between();
      let absname,repname,th,ath,rth = Hashtbl.find tydefs name in
      let _,thid = dedup_thm th in
      incr n_redecl;
      typedef_lines name absname repname th thid ath rth
    end else Hashtbl.replace declared_tys name ()

  and typedef_lines name absname repname th thid ath rth =
    let repprop,witness = dest_comb(concl th) in
    let _,reptypeid = dedup_type (type_of witness) in
    let _,reppropid = dedup_term repprop in
    let tyvars = sort (<=) (type_vars_in_term repprop) in
    let words = name::absname::repname::(map dest_vartype tyvars) in
    let text = "]" ^ (String.concat "]" words) ^ "]" in
    trace 'A' [typeid2compress reptypeid;termid2compress reppropid;thmid2compress thid] text;
    Hashtbl.replace declared_tys name ();
    Hashtbl.replace declared_consts absname ();
    Hashtbl.replace declared_consts repname ();
    pending := true; incr n_decl;
    Hashtbl.replace noname (thm_line ath) ();
    trace 'D' [-1] "";
    pending := true;
    Hashtbl.replace noname (thm_line rth) ()

  (* the theorem line behind an inference line; registers th, its number    *)
  and thm_line th =
    let h,c = dest_thm th in
    let ids = map (fun t -> snd(dedup_term t)) (h@[c]) in
    trace 't' (map termid2compress ids) "";
    pending := false;
    let id = Dynarray.length id2thm in
    Dynarray.add_last id2thm th;
    Hashtbl.add thm2id th id;
    id

  (* a theorem that a rule is given: the table's object and its number. A   *)
  (* theorem of an earlier segment enters here: without hypotheses as an    *)
  (* axiom line with its statement (unless its statement brought in the     *)
  (* definition that proves it), with hypotheses through import_hyp         *)
  and dedup_thm th =
    try let id = Hashtbl.find thm2id th in Dynarray.get id2thm id,id
    with Not_found -> begin
      between();
      if hyp th = [] then begin
        let _,cid = dedup_term (concl th) in
        if Hashtbl.mem thm2id th then dedup_thm th else begin
          trace 'X' [termid2compress cid] "";
          pending := true; incr n_decl; incr n_import;
          let id = thm_line th in
          Hashtbl.replace noname id ();
          th,id
        end
      end else !import_hyp th
    end

  let type2compress ty = typeid2compress (Hashtbl.find type2id ty)
  let term2compress tm = termid2compress (Hashtbl.find term2id tm)

  (* ===== inferences *)

  (* the table's object if the result of a rule is not new *)
  let known result =
    try Some (Dynarray.get id2thm (Hashtbl.find thm2id result))
    with Not_found -> None

  (* a new result: its inference line and its theorem line *)
  let new_thm tag ids result =
    trace tag ids "";
    pending := true; incr n_inf;
    ignore (thm_line result);
    result

  let oneterm tag inf tm =
    if !tracing && not !quiet then begin
      if !seg_bytes >= !hard_next then !hard_cut ();
      let tm,tmid = dedup_term tm in
      let result = inf tm in
      match known result with
      | Some th -> th
      | None -> new_thm tag [termid2compress tmid] result
    end else inf tm

  let trace_BETA = oneterm 'B' orig_BETA
  let trace_REFL = oneterm 'R' orig_REFL
  let trace_ASSUME = oneterm 'U' orig_ASSUME
  let trace_new_axiom = oneterm 'X' orig_new_axiom

  let twothms tag inf th1 th2 =
    if !tracing && not !quiet then begin
      if !seg_bytes >= !hard_next then !hard_cut ();
      let th1,id1 = dedup_thm th1 in
      let th2,id2 = dedup_thm th2 in
      let result = inf th1 th2 in
      match known result with
      | Some th -> th
      | None -> new_thm tag (map thmid2compress [id1;id2]) result
    end else inf th1 th2

  let trace_MK_COMB(th1,th2) =
    twothms 'E' (fun th1 th2 -> orig_MK_COMB(th1,th2)) th1 th2
  let trace_EQ_MP = twothms 'P' orig_EQ_MP
  let trace_TRANS = twothms 'V' orig_TRANS
  let trace_DEDUCT_ANTISYM_RULE = twothms 'Z' orig_DEDUCT_ANTISYM_RULE

  let trace_ABS tm th =
    if !tracing && not !quiet then begin
      if !seg_bytes >= !hard_next then !hard_cut ();
      let tm,tmid = dedup_term tm in
      let th,thid = dedup_thm th in
      let result = orig_ABS tm th in
      match known result with
      | Some th -> th
      | None -> new_thm 'F' [termid2compress tmid;thmid2compress thid] result
    end else orig_ABS tm th

  let trace_INST tmlist th =
    if !tracing && not !quiet then begin
      if !seg_bytes >= !hard_next then !hard_cut ();
      let th,thid = dedup_thm th in
      let tmlist = map (fun (w,v) -> fst(dedup_term w),fst(dedup_term v)) tmlist in
      let result = orig_INST tmlist th in
      match known result with
      | Some th -> th
      | None ->
        let flat = List.flatten (map (fun (w,v) -> [v;w]) tmlist) in
        new_thm 'S' ((thmid2compress thid)::(map term2compress flat)) result
    end else orig_INST tmlist th

  let trace_INST_TYPE tylist th =
    if !tracing && not !quiet then begin
      if !seg_bytes >= !hard_next then !hard_cut ();
      let th,thid = dedup_thm th in
      let tylist = map (fun (z,y) -> fst(dedup_type z),fst(dedup_type y)) tylist in
      let result = orig_INST_TYPE tylist th in
      match known result with
      | Some th -> th
      | None ->
        let flat = List.flatten (map (fun (z,y) -> [y;z]) tylist) in
        new_thm 'T' ((thmid2compress thid)::(map type2compress flat)) result
    end else orig_INST_TYPE tylist th

  let trace_new_basic_definition tm =
    if !tracing && not !quiet then
      let tm,tmid = dedup_term tm in
      let result = orig_new_basic_definition tm in
      let c,_ = dest_eq tm in
      let cname,_ = dest_var c in
      trace 'C' [termid2compress tmid] cname;
      Hashtbl.replace declared_consts cname ();
      Hashtbl.replace constdefs cname (tm,result);
      pending := true; incr n_inf;
      Hashtbl.replace noname (thm_line result) ();
      result
    else orig_new_basic_definition tm

  let trace_new_basic_type_definition tyname (absname,repname) th =
    if !tracing && not !quiet then
      let th,thid = dedup_thm th in
      let ath,rth = orig_new_basic_type_definition tyname (absname,repname) th in
      Hashtbl.replace tydefs tyname (absname,repname,th,ath,rth);
      Hashtbl.replace absrep2ty absname tyname;
      Hashtbl.replace absrep2ty repname tyname;
      incr n_inf;
      typedef_lines tyname absname repname th thid ath rth;
      ath,rth
    else orig_new_basic_type_definition tyname (absname,repname) th

  (* ===== theorem names *)

  let names_saved_already = (Hashtbl.create 100 : (string,unit) Hashtbl.t)

  let trace_nameonethm(name,th) =
    if !tracing && not (Hashtbl.mem names_saved_already name) then begin
      assert(String.length(name) > 0);
      let _,id = dedup_thm th in
      trace '/' [thmid2compress id] name;
      Hashtbl.add names_saved_already name ()
    end

  let trace_namethm l = List.iter trace_nameonethm (List.rev l)

  (* ===== switch (as in the original) *)

  let REFL = if enabled then trace_REFL else orig_REFL
  let TRANS = if enabled then trace_TRANS else orig_TRANS
  let MK_COMB = if enabled then trace_MK_COMB else orig_MK_COMB
  let ABS = if enabled then trace_ABS else orig_ABS
  let BETA = if enabled then trace_BETA else orig_BETA
  let ASSUME = if enabled then trace_ASSUME else orig_ASSUME
  let EQ_MP = if enabled then trace_EQ_MP else orig_EQ_MP
  let DEDUCT_ANTISYM_RULE =
    if enabled then trace_DEDUCT_ANTISYM_RULE else orig_DEDUCT_ANTISYM_RULE
  let INST_TYPE = if enabled then trace_INST_TYPE else orig_INST_TYPE
  let INST = if enabled then trace_INST else orig_INST

  let new_axiom = if enabled then trace_new_axiom else orig_new_axiom
  let new_basic_definition =
    if enabled then trace_new_basic_definition else orig_new_basic_definition
  let almost_new_basic_type_definition =
    if enabled then trace_new_basic_type_definition
    else orig_new_basic_type_definition

  (* ===== hypotheses over a cut: discharge and undischarge by the ten      *)
  (* primitive rules alone (the rules above: traced, or not when quiet)     *)

  let xb = mk_var("x",bool_ty)
  let tt_abs = mk_abs(xb,xb)
  let tt_tm = mk_eq(tt_abs,tt_abs)                  (* TT *)

  let p_AP_TERM tm th = MK_COMB(REFL tm,th)
  let p_AP_THM th tm = MK_COMB(th,REFL tm)

  let p_SYM th =
    let tm = concl th in
    let l,_ = dest_eq tm in
    let lth = REFL l in
    EQ_MP (MK_COMB(p_AP_TERM (rator (rator tm)) th,lth)) lth

  (* |- (\v. t) s = t[s/v] *)
  let p_BETA tm =
    let f,s = dest_comb tm in
    let v,_ = dest_abs f in
    if s = v then BETA tm else INST [s,v] (BETA (mk_comb(f,v)))

  (* A |- p  to  A |- p = TT, and back *)
  let p_EQT_INTRO th = DEDUCT_ANTISYM_RULE th (REFL tt_abs)
  let p_EQT_ELIM th = EQ_MP (p_SYM th) (REFL tt_abs)

  (* fab = \f. f u w, sel = \x y. x or \x y. y:  |- fab sel = u (or w) *)
  let p_select fab sel =
    let r1 = p_BETA (mk_comb(fab,sel)) in
    let su,w = dest_comb (rand(concl r1)) in
    let r3 = p_AP_THM (p_BETA su) w in
    let r4 = p_BETA (rand(concl r3)) in
    TRANS r1 (TRANS r3 r4)

  (* A |- (\f. f a c) = (\f. f TT TT)  to  A |- a (sel = \x y. x) or A |- c *)
  let p_conjunct sel th =
    let l,r = dest_eq(concl th) in
    let th1 = p_AP_THM th sel in
    let lth = p_select l sel in
    let rth = p_select r sel in
    p_EQT_ELIM (TRANS (p_SYM lth) (TRANS th1 rth))

  (* A1 |- a, A2 |- c  to  A1 u A2 |- (\f. f a c) = (\f. f TT TT) *)
  let p_CONJ f th1 th2 =
    ABS f (MK_COMB(MK_COMB(REFL f,p_EQT_INTRO th1),p_EQT_INTRO th2))

  (* A |- c  to  A - {a} |- ((\f. f a c) = (\f. f TT TT)) = a *)
  let p_DISCH f sel1 a th =
    let th1 = p_CONJ f (ASSUME a) th in
    let th2 = p_conjunct sel1 (ASSUME (concl th1)) in
    DEDUCT_ANTISYM_RULE th1 th2

  (* A |- ((\f. f a c) = (\f. f TT TT)) = a  to  A u {a} |- c *)
  let p_UNDISCH sel2 th =
    let _,a = dest_eq(concl th) in
    p_conjunct sel2 (EQ_MP (p_SYM th) (ASSUME a))

  (* variables that are not free in th, the two selectors *)
  let disch_vars th =
    let avoid = (concl th)::(hyp th) in
    let fty = mk_fun_ty bool_ty (mk_fun_ty bool_ty bool_ty) in
    let f = variant avoid (mk_var("f",fty)) in
    let x = variant avoid xb in
    let y = variant avoid (mk_var("y",bool_ty)) in
    f,mk_abs(x,mk_abs(y,x)),mk_abs(x,mk_abs(y,y))

  (* a1, .., an |- c  to  |- D(a1, D(a2, .. D(an, c))) *)
  let disch_all th =
    let f,sel1,_ = disch_vars th in
    itlist (p_DISCH f sel1) (hyp th) th

  (* and back; th gives the variables and the number of hypotheses *)
  let undisch_all th dth =
    let _,_,sel2 = disch_vars th in
    let rec go k th' = if k = 0 then th' else go (k - 1) (p_UNDISCH sel2 th') in
    go (length (hyp th)) dth

  (* a theorem with hypotheses of an earlier segment: the axiom of its      *)
  (* discharged form (made here by untraced rules, so that the session has  *)
  (* no axiom more), undischarged under the tracer; th itself becomes the   *)
  (* table's object                                                         *)
  let import_hyp_thm th =
    quiet := true;
    let dth = (try disch_all th with e -> (quiet := false; raise e)) in
    quiet := false;
    let dth,_ = dedup_thm dth in
    incr deriving;
    let uth = (try undisch_all th dth with e -> (decr deriving; raise e)) in
    decr deriving;
    if not (equals_thm uth th) then
      failwith "holtrace_save: the undischarged theorem differs";
    let id = Hashtbl.find thm2id uth in
    Dynarray.set id2thm id th;
    Hashtbl.replace thm2id th id;
    Hashtbl.replace noname id ();
    incr n_import_hyp;
    th,id

  let _ = (import_hyp := (fun th ->
    try import_hyp_thm th
    with e ->
      fatal ("the import of a theorem with hypotheses failed: " ^ Printexc.to_string e)))

  (* ===== the cut *)

  let holtrace_rss_kb() =
    try
      let ic = open_in "/proc/self/status" in
      let r = ref 0 in
      (try
         while !r = 0 do
           let l = input_line ic in
           if String.length l > 6 && String.sub l 0 6 = "VmRSS:" then
             r := Scanf.sscanf l "VmRSS: %d" (fun x -> x)
         done
       with End_of_file -> ());
      close_in ic; !r
    with _ -> 0

  let manifest s =
    let oc = open_out_gen [Open_append;Open_creat;Open_text] 0o644 (prefix ^ ".manifest") in
    output_string oc s; close_out oc

  (* after a refused cut: not again below this size *)
  let cut_retry = ref 0

  let segment_line nalive nnamed nhyp =
    Printf.sprintf "SEG %d %s bytes=%d types=%d terms=%d thms=%d infs=%d"
      !seg (segfile !seg) !seg_bytes (Dynarray.length id2type)
      (Dynarray.length id2term) (Dynarray.length id2thm) !n_inf
    ^ Printf.sprintf " alive=%d named=%d hyp=%d" nalive nnamed nhyp
    ^ Printf.sprintf " imports=%d hypimports=%d redecl=%d"
        !n_import !n_import_hyp !n_redecl

  let empty_tables() =
    Dynarray.reset id2type; Hashtbl.reset type2id;
    Dynarray.reset id2term; Hashtbl.reset term2id;
    Dynarray.reset id2thm; Hashtbl.reset thm2id;
    Hashtbl.reset noname;
    Hashtbl.reset names_saved_already;
    reset_declared(); reset_counters();
    need_version := true; cut_retry := 0; hard_next := hard_limit

  (* the theorems of the open segment that are alive: they are held by a    *)
  (* weak array alone while a full major collection runs; then the table of *)
  (* theorems is filled again with the survivors (numbers unchanged)        *)
  let survivors() =
    let n = Dynarray.length id2thm in
    let w = Weak.create (n + 1) in
    for i = 0 to n - 1 do Weak.set w i (Some (Dynarray.get id2thm i)) done;
    Dynarray.clear id2thm;
    Hashtbl.reset thm2id;
    Gc.full_major();
    let alive = ref [] in
    for i = n - 1 downto 0 do
      (match Weak.get w i with
       | Some th -> alive := (i,th) :: !alive
       | None -> ())
    done;
    for i = 0 to n - 1 do Dynarray.add_last id2thm some_thm done;
    List.iter (fun (i,th) -> Dynarray.set id2thm i th) !alive;
    List.iter (fun (i,th) -> Hashtbl.replace thm2id th i) !alive;
    !alive

  let inside = ref false    (* true for a cut made inside a phrase *)

  let cut_body() =
      let t0 = Sys.time() and r0 = holtrace_rss_kb() in
      let alive = survivors() in
      let todo = List.filter (fun (i,_) -> not (Hashtbl.mem noname i)) alive in
      let nhyp = ref 0 in
      (* the numbers to name: a survivor without hypotheses itself, one with *)
      (* hypotheses by its discharged form, derived here in the open segment *)
      let number (i,th) =
        if hyp th = [] then i
        else (incr nhyp; Hashtbl.find thm2id (disch_all th)) in
      let ids =
        (try Some (List.map number todo)
         with Failure s ->
           (Printf.printf "@@HTCUT-REFUSED seg=%d: %s@@\n%!" !seg s; None)) in
      match ids with
      | None ->
        cut_retry := !seg_bytes + !holtrace_cut_limit / 4; false
      | Some ids ->
        let k = ref 0 in
        List.iter (fun id ->
          incr k; trace '/' [thmid2compress id] ("HTL_" ^ string_of_int !k)) ids;
        close_out !fd;
        let line = segment_line (List.length alive) !k !nhyp
                   ^ (if !inside then " inside" else "") in
        manifest (line ^ "\n");
        closed_bytes := !closed_bytes + !seg_bytes;
        seg_bytes := 0;
        empty_tables();
        incr seg;
        fd := open_out_bin (segfile !seg);
        let t1 = Sys.time() in
        if compact_at_cut then Gc.compact();
        Printf.printf "@@HTCUT %s cut_s=%.1f compact_s=%.1f rss_kb=%d->%d@@\n%!"
          line (t1 -. t0) (Sys.time() -. t1) r0 (holtrace_rss_kb());
        true

  let cut() =
    if not (!tracing && segmented) || !quiet || !pending || !in_cut
       || !deriving > 0
    then false else begin
      in_cut := true;
      let r =
        (try cut_body()
         with e -> fatal ("the cut failed: " ^ Printexc.to_string e)) in
      in_cut := false;
      r
    end

  (* the cut inside a phrase (HOLTRACE_CUT_HARD_MB), called at the entry of *)
  (* a rule; after a cut that was not made: again a quarter of the limit on *)
  let _ = (hard_cut := (fun () ->
    if !deriving = 0 && not !in_cut then begin
      inside := true;
      let r = (try cut() with e -> (inside := false; raise e)) in
      inside := false;
      if not r then hard_next := !seg_bytes + hard_limit / 4
    end))

  let cut_check() =
    if !tracing then begin
      flush !fd;
      if !holtrace_cut_limit > 0 && !seg_bytes >= !holtrace_cut_limit
         && !seg_bytes >= !cut_retry
      then ignore (cut())
    end

  let trace_stop() =
    if !tracing then begin
      if !need_version then begin
        trace_string "HOLTrace 1\n"; need_version := false
      end;
      close_out !fd;
      tracing := false;
      if segmented then begin
        let line = segment_line 0 0 0 ^ " last" in
        manifest (line ^ "\n");
        closed_bytes := !closed_bytes + !seg_bytes;
        seg_bytes := 0;
        Printf.printf "@@HTSTOP %s rss_kb=%d@@\n%!" line (holtrace_rss_kb())
      end
    end

  let holtrace_nameonethm = if enabled then trace_nameonethm else ignore
  let holtrace_namethm = if enabled then trace_namethm else ignore
  let holtrace_stop = if enabled then trace_stop else ignore

  let holtrace_cut = cut
  let holtrace_cut_check = cut_check
  let holtrace_segment() = !seg
  let holtrace_segment_bytes() = !seg_bytes
  let holtrace_total_bytes() = !closed_bytes + !seg_bytes

  (* ===== even if tracing is disabled, save typedef theorems (original) *)

  let typedef_thms = ref ([]:thm list)

  let new_basic_type_definition tyname (absname,repname) th =
    let ath,rth = almost_new_basic_type_definition tyname (absname,repname) th in
    typedef_thms := rth::ath::!typedef_thms;
    ath,rth

  let holtrace_typedef_thms() = !typedef_thms

end

include Holtrace_save

Printf.printf("===== finished loading holtrace_save (variant with cuts)\n");;
