(* Compact JSON for json_ex.fut. Stream records without whitespace or a final
 * newline. IDs are uniform in 0..9; scores are signed hundredths in
 * -1000.00..1000.00. JSON objects are serialized by sml-json.
 * Extra fields aux01..aux04 are signed integers; adding them does not
 * consume the ID/score random stream. Statistics go to stderr.
 * The reference sum uses integer cents; floating-point reductions can differ
 * slightly through rounding. Memory usage is independent of output size. *)

val fields = ref 2

fun usage () =
    TextIO.output (TextIO.stdErr,
      "Usage: gen_json.exe [--mb N | --bytes N | --records N] [--seed N] [--fields 2..6] [-o FILE]\n" ^
      "Default: approximately 100 MB (decimal), seed 1, output to stdout.\n" ^
      "Size targets include brackets and may be exceeded by one record.\n")

fun fail msg = (TextIO.output (TextIO.stdErr, msg ^ "\n");
                usage (); OS.Process.exit OS.Process.failure)

fun natural s =
    if size s > 0 andalso List.all Char.isDigit (String.explode s) then
      case Int.fromString s of SOME n => n | NONE => fail "Invalid integer"
    else fail ("Expected a nonnegative integer: " ^ s)

datatype amount = Bytes of Int.int | Records of Int.int

fun parse ([], amount, seed, output) = (amount, seed, output)
  | parse ("--help"::_, _, _, _) = (usage (); OS.Process.exit OS.Process.success)
  | parse ("--fields"::s::rest, a, seed, out) =
      let val n = natural s
      in if n < 2 orelse n > 6 then fail "Fields must be between 2 and 6"
         else (fields := n; parse (rest, a, seed, out)) end
  | parse ("--seed"::s::rest, a, _, o') =
      let val n = natural s
      in if n > 2147483646 then fail "Seed must be at most 2147483646"
         else parse (rest, a, Real.fromInt n, o') end
  | parse ("-o"::p::rest, a, s, _) = parse (rest, a, s, SOME p)
  | parse (flag::n::rest, a, s, o') =
      if flag = "--mb" orelse flag = "--bytes" orelse flag = "--records" then
        let val _ = case a of NONE => () | SOME _ => fail "Specify only one size or record count"
            val n = natural n
            val target = if flag = "--records" then Records n
                         else Bytes (if flag = "--mb" then n * 1000000 else n)
            val _ = case target of Bytes n => if n < 2 then fail "Size must be at least 2 bytes" else ()
                                 | _ => ()
        in parse (rest, SOME target, s, o') end
      else fail ("Unknown option: " ^ flag)
  | parse _ = fail "Missing option argument"

fun decimal (c:Int.int) =
    let val a = Int.abs c
        val frac = Int.toString (a mod 100)
    in (if c < 0 then "-" else "") ^ Int.toString (a div 100) ^ "." ^
       (if size frac = 1 then "0" else "") ^ frac
    end

fun emitRecord out rng first =
    let fun random n = Real.floor (Real.fromInt n * Random.random rng)
        val id = random 10
        val cents = random 200001 - 100000
        val extras = List.tabulate (!fields - 2, fn i =>
          ("aux0" ^ Int.toString (i+1),
           Json.NUMBER (let val v = ((i+1)*7919 + cents + id*104729) mod 200001 - 100000
                        in if v < 0 then "-" ^ Int.toString (~v) else Int.toString v end)))
        val obj = Json.OBJECT (Json.objFromList
            ([("id", Json.NUMBER (Int.toString id)),
             ("score", Json.NUMBER (decimal cents))] @ extras))
        (* sml-json inserts spaces after commas. Removing them is safe for
         * these fixed keys and numeric values, not arbitrary JSON strings. *)
        val compact = String.translate
            (fn c => if Char.isSpace c then "" else String.str c)
            (Json.toString obj)
        val row = (if first then "" else ",") ^ compact
        val () = TextIO.output (out, row)
    in (size row, id, cents) end

fun main () =
    let val (amount, seed, output) = parse (CommandLine.arguments (), NONE, 1.0, NONE)
        val target = case amount of SOME a => a | NONE => Bytes 100000000
        val out = case output of NONE => TextIO.stdOut
                               | SOME "-" => TextIO.stdOut
                               | SOME p => TextIO.openOut p
        val rng = Random.newgenseed seed
        fun more (bytes, count) = case target of Bytes n => bytes < n | Records n => count < n
        val bytes = ref 2
        val count = ref 0
        val matches = ref 0
        val total = ref 0
        val () = TextIO.output (out, "[")
        (* An imperative driver keeps stack usage bounded with MLKit. *)
        val () = while more (!bytes, !count) do
          let val (len, id, cents) = emitRecord out rng (!count = 0)
          in bytes := !bytes + len;
             count := !count + 1;
             if id = 5 then (matches := !matches + 1; total := !total + cents) else ()
          end
        val (bytes, count, matches, total) = (!bytes, !count, !matches, !total)
        val () = TextIO.output (out, "]")
        val () = TextIO.flushOut out
        val () = case output of SOME p => if p = "-" then () else TextIO.closeOut out | NONE => ()
    in TextIO.output (TextIO.stdErr,
         "bytes=" ^ Int.toString bytes ^ " records=" ^ Int.toString count ^
         " matches_id_5=" ^ Int.toString matches ^
         " expected_sum_id_5=" ^ decimal total ^ "\n")
    end

val () = main () handle ex => fail (General.exnMessage ex)
