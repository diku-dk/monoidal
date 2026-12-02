# Composable Monoids in Futhark [![CI](https://github.com/diku-dk/monoidal/workflows/CI/badge.svg)](https://github.com/diku-dk/monoidal/actions) [![Documentation](https://futhark-lang.org/pkgs/github.com/diku-dk/monoidal/status.svg)](https://futhark-lang.org/pkgs/github.com/diku-dk/monoidal/latest/)

A library for composable monoids in Futhark. The library allows for processing
formatted byte sequences using a single monoidal operation. Examples include
finding the maximum average of grouped floats and computing a sum of products,
with nested parentheses of a predefined depth. The library is documented in the
tech report [Generic Combinators for Monoid Nesting in Futhark](https://elsman.com/pdf/monoids.pdf)
and is heavily inspired by Oleg Kiselyov's paper [More Fun with Monoids](https://okmij.org/ftp/Algorithms/monoid-fun.pdf)
and the associated OCaml code.

For examples, consult the file [monoidal_ex.fut](lib/github.com/diku-dk/monoidal/monoidal_ex.fut).

This package also contains monoid-based functionality for majority voting
through a parameterised module
[`mk_majority`](lib/github.com/diku-dk/monoidal/majority.fut). This monoid-based
functionality is also described in details in Oleg Kiselyov's paper
[More Fun with Monoids](https://okmij.org/ftp/Algorithms/monoid-fun.pdf).

## Installation

```
$ futhark pkg add github.com/diku-dk/monoidal
$ futhark pkg sync
```

## An Example Explained

Consider a large text file containing floats separated by commas
(`,`) and grouped by bars (`|`). An input text file may contain the string
`"12.1,45.3|10,93.2,2|23"`. Now consider the task of computing the maximum of the
averages of the groups of floats. Here is how we can construct a monoid for
carrying out the task:

```futhark
module max_avgs : { val red [n] : [n]u8 -> f64 } = {
  open monoidal

  module avg (X:numeric) : monoid with i = X.t with o = X.t = {
    open dup { type i = X.t }
	     (prod (sum X) (count { type i = X.t }))
    type o = X.t
    def obs (t:t) : o =
      let (s,c) = obs t
      in if c == 0 then X.i64 0 else s X./ (X.i64 c)
  }

  module groups = chunk (max f64) (optone f64) { def del_ign (c:u8) : bool = c == '|' }
  module items = chunk (avg f64) groups { def del_ign (c:u8) : bool = c == ',' }
  module M = chunk (float f64) items { def del_ign (_ :u8) : bool = false }

  module T = with_gen M {
    type i = u8
    def gen (c:i) : M.i =
      if ('0' <= c && c <= '9') || c == '.' || c == '-' then #E c else #Del c
  }

  def red [n] (xs:[n]u8) : f64 =
    reduce T.op T.ne (map T.gen xs) |> T.obs
}
```

We first define a monoid for computing the average of a series of values. This
monoid uses the `prod` monoid combinator for maintaining the sum and the count of
underlying values. It also uses the `with_obs` combinator for refining how
monoid values are observed (using float division). We then use the `chunk`
combinator for defining which monoid is used on values separated by commas and
which monoid is used on values that are observed by the grouping. The `chunk`
combinator is also used for parsing the individual floats and for passing the
floats to the higher-level monoid. Finally, we define an operation `red`, which
takes a sequence of characters and uses the defined monoid to process the
sequence.

```
$ futhark repl lib/github.com/diku-dk/monoidal/monoidal_ex.fut
[0]> max_avgs.red "12.1,45.3|10,93.2,2|23"
35.06666666666667
```

## Simple JSON queries

The [monoidal_json.fut](lib/github.com/diku-dk/monoidal/monoidal_json.fut)
library builds on the functionality of
[monoidal.fut](lib/github.com/diku-dk/monoidal/monoidal.fut). Its JSON-specific
combinators describe supported fields, records, and arrays; the generic monoidal
combinators provide projection, filtering, and aggregation. Parsing and
aggregation are composed into a single reduction over the input bytes.

For example, the following query sums `score` for records whose `id` is 5:

```json
[{"id":5,"score":8.25},{"id":2,"score":2.0},{"id":5,"score":2.25}]
```

The result is `10.5`. The query in
[json_ex.fut](lib/github.com/diku-dk/monoidal/json_ex.fut) is constructed as follows:

```futhark
import "monoidal"
import "monoidal_json"
module M = monoidal
module J = monoidal_json

-- Convert the schema's nested tuple to a named record at observation.
type row = {id:u64,score:f64}
module Record = {
  local module Id = J.field {type t=u64} J.nat {
    def key = J.Key.pack "id"
    def default = 0u64
  }
  local module Score = J.field {type t=f64} J.number {
    def key = J.Key.pack "score"
    def default = 0f64
  }
  local module Fields = J.Record.Succ Id (J.Record.Succ Score J.Record.Zero)
  local module Parsed = J.Record.Make Fields
  open Parsed.with_obs {
    type o = row
    def obs ((id,(score,())):Fields.v) : o = {id,score}
  }
}
module ScoreSum = M.sum f64
module ProjectedScores = M.with_gen ScoreSum {
  type i = Record.v
  def gen (r:i) = r.score
}
module Scores = M.input_filter ProjectedScores {def pred (r:Record.v) = r.id == 5}
module Query = J.array_records Record Scores

def query (xs:[]u8) : opt f64 =
  Query.obs (reduce Query.op Query.ne (map Query.gen xs))
```

`Record.Zero` and `Record.Succ` assemble the field schema, `Record.Make`
constructs the parser, and its `with_obs` converts the tuple into a named record.
`input_filter` makes valid records with other IDs contribute the sum's neutral
element, zero. Invalid records still cause the query to fail. The query returns
`#some sum` on success and `#none` on malformed input; the example's `main` entry
point exposes this as `(true, sum)` or `(false, 0)`.

### Running the example

From the repository root, compile the supplied example with the sequential C
backend and create a small input file. Use `printf` to avoid a trailing newline,
since this restricted parser does not accept whitespace:

```sh
futhark c -o /tmp/json_ex lib/github.com/diku-dk/monoidal/json_ex.fut
printf '%s' '[{"id":5,"score":8.25},{"id":2,"score":2.0},{"id":5,"score":2.25}]' > /tmp/id-score.json
jq -Rs . < /tmp/id-score.json | futhark dataset --binary | /tmp/json_ex
```

This prints:

```text
true
10.5f64
```

Here `jq -Rs .` encodes the file contents as a string, and `futhark dataset`
converts that string to a binary `[]u8`. This only wraps the input bytes;
`json_ex` performs the JSON parsing and query evaluation.

For multicore execution, compile with `futhark multicore` and choose the number
of workers:

```sh
futhark multicore -o /tmp/json_ex_mc lib/github.com/diku-dk/monoidal/json_ex.fut
jq -Rs . < /tmp/id-score.json | futhark dataset --binary |
  /tmp/json_ex_mc --num-threads 4
```

### Supported fragment

Fields may appear in any order. Missing fields use their configured defaults;
duplicate fields take the last value. Malformed values cause failure. Keys use
a 32-bit polynomial hash and a 32-bit power, so the parser summary occupies
eight bytes. For a byte sequence of length `n`, the power is `131^n` modulo
`2^32`. Concatenation combines `(h,p)` and `(g,q)` as `(h*q+g,p*q)`, with
wrapping `u32` arithmetic. This operation is associative; `(0,1)` is its
neutral element. No exponent calculation, table, or explicit length bound is
needed. Valid powers remain odd, so zero power represents absorbing failure
for disallowed characters.

`Record.Make` rejects configured keys with identical hash/power pairs,
including duplicate spellings. This check preserves the existing schema
interface; it does not rehash keys automatically. Unknown keys normally fail,
but an unknown spelling that collides with a configured key cannot be
distinguished from it. Key matching is probabilistic, not cryptographic. For equal-length keys,
only the 32-bit hash distinguishes their contents; the power is identical.

This is deliberately a restricted JSON fragment: quoted keys are nonempty sequences of
ASCII letters, digits, or underscores, with no explicit length bound. Whitespace,
escapes, and nested field values are unsupported. Records must be nonempty, but arrays may be empty. The `nat`
parser allows leading zeros and wraps on overflow; `number` accepts decimal
notation with at most 18 digits and no exponent. These parsers do not validate
the full JSON grammar.

### Sharing value parsers and skipping values

`Record.Fields` binds one value parser for a group of keys. Its `Succ`
constructor adds a key and default without adding another parser state.
`Record.SuccMany` inserts the group into a schema; the group's output is
kept as a nested tuple. Existing single-field `Record.Succ` remains available.
For example, inside the record module where `Id` and `Score` are defined:

```futhark
module Int = M.int_try i64
module IntFields = J.Record.Fields {type t=i64} Int
module Extras =
  IntFields.Succ {def key=J.Key.pack "aux01" def default=0i64}
    (IntFields.Succ {def key=J.Key.pack "aux02" def default=0i64}
      IntFields.Zero)
module Fields = J.Record.Succ Id
  (J.Record.Succ Score (J.Record.SuccMany Extras J.Record.Zero))
```

Here `Extras.v` is `(i64,(i64,()))`, and `Fields.v` is
`(u64,(f64,(Extras.v,())))`. Use the record parser's `with_obs` to project
this tuple to the desired result. Defaults, last-duplicate-wins behaviour,
arbitrary input field order, and schema-collision checks apply across groups.
Sharing is explicit: separate groups still have separate parser states even
if they use the same parser. Sharing an output type alone does not establish
that two parsers accept the same inputs.

For unused numeric fields, `J.skip_int` and `J.skip_float` return `opt ()`
and validate only these complete-token grammars:

```
skip_int:   -?(0|[1-9][0-9]*)
skip_float: -?(0|[1-9][0-9]*)(\.[0-9]+)?
```

They impose no digit-count, range, or precision limit. Leading zeros,
whitespace, a leading `+`, exponents, incomplete fractions, NaN, and Infinity
are rejected. Unlike discarding the output of `int_try`, skipping does not
perform representation checks. Integer summaries use `u16`, and float
summaries use `u32`; they encode DFA transitions and combine by composition,
without numeric accumulation, powers, or overflow-check divisions.

Use `J.Record.Fields {type t=()} J.skip_float` and `default=()` to share
one validator across several ignored fields. Malformed values still fail,
including in records rejected by a subsequent query filter. See
[json_skip_ex.fut](lib/github.com/diku-dk/monoidal/json_skip_ex.fut) for a
complete ID/score query with two ignored numeric fields.

For trusted flat values, `Record.SuccSkip {def key=J.Key.pack "aux01"} Rest`
recognises a key but adds no value-parser state, result slot, or default.
It returns the neutral update for that field. Unlike `skip_int`/`skip_float`,
it accepts malformed and empty values. Existing record syntax still applies:
commas/braces delimit fields/records, an extra colon is rejected, and quoted
strings containing delimiters or nested containers are not supported. This
is not a general JSON-value skipper. Remaining value parsers still process
fragments in parallel; the optimisation is avoiding an additional parser.
Schema-collision checks also apply to skipped keys.

To ignore every unconfigured key, use `Record.MakeSkipOthers Fields` in
place of `Record.Make Fields`. Its `with_obs` and `body` interfaces are the
same. Known fields retain their parsers, defaults, and duplicate behaviour;
invalid known values still fail. Unknown fields produce the neutral update,
without a default or result slot. The same permissive flat-value restrictions
as `SuccSkip` apply, and keys must still follow the supported quoted-key syntax.
See [json_skip_others_ex.fut](lib/github.com/diku-dk/monoidal/json_skip_others_ex.fut).

Key parsing was already shared: `Record.Make` uses one `quoted_key` parser
inside `delim_prod`, outside the field recursion. Chunk/enclosure summaries
retain a fixed number of boundary copies, independent of field count.
Each field still has its own key constant and matching comparison.

### Depth-two objects with shared parsers

`J.Nesting Shared` builds one outer object layout and several inner layouts.
`Shared` is a total byte parser, or an explicit `M.dup`/`M.prod` bundle of
parsers. Views select from `Shared.o`; adding a view adds record updates,
not another copy of the primitive parser. Keys may have different meanings
in different views. The parent field key selects the relevant inner result.

The builder provides:

- `N.View.Zero`, `N.View.Succ`, and `N.View.with_obs` for inner layouts.
  Each field supplies a key, default, and `get : Shared.o -> opt v`.
- `N.View.Skip` to discard an explicitly named primitive field without an
  output slot or value validation, while preserving structural checks.
- `N.Views.Single` and `N.Views.Pair` to collect independent interpretations.
  Pair's `left` and `right` functions select results without numeric role IDs.
- `N.Outer Inner`, whose `Zero`, `Scalar`, and `Nested` combinators construct
  the outer layout. `Nested.get` selects from `Inner.v`.
- `Outer.Make Fields` and its captured `with_obs` projection, with both a
  complete record parser and a body parser.

See [json_nested_ex.fut](lib/github.com/diku-dk/monoidal/json_nested_ex.fut)
for Position and Measurement layouts sharing one number parser. It accepts:

```json
{"id":5,"position":{"x":12.5,"y":3},"measurement":{"value":8.1,"quality":2}}
```

[json_nested_query.fut](lib/github.com/diku-dk/monoidal/json_nested_query.fut)
uses `J.newline_records Feature Selected` with the generic monoidal filter,
projection, and sum combinators to aggregate selected measurements from
compact records separated by newlines. The utility accepts a complete record
parser (flat or nested) and an aggregation monoid; malformed records propagate
failure even when the query would filter them out.
It requires at least one record and no trailing newline. This example does
not parse a JSON array.

Both object levels require nonempty records. Missing fields use their
explicit defaults, duplicate fields keep the last valid value, and a malformed
known field remains a failure even if followed by a valid duplicate. Unknown
keys, extra object depth, escapes, and whitespace are rejected, apart from
the deliberately unvalidated primitive values of Skip. The numeric example
also rejects strings and arrays; the builder below extends these leaf types.
Primitive parsers and view callbacks must be total: an unused interpretation
may fail via `#none`, but must not assert while parsing fragments.

The experimental `J.NestingArrays Shared Element` adds key-valued strings
and coordinate pairs. Compilation remains substantial despite reducing the
generated C considerably; see [the M5 compilation notes](docs/nested-json.txt).
`Shared` can include `J.quoted_key`; `Element` provides `type v` and a total
primitive byte parser returning `opt v`. Views receive
`#Scalar Shared.o | #Pair (Element.v,Element.v) | #Invalid`. The pair's comma
is hidden from the surrounding record parser. Arrays must contain exactly
two primitive elements; nested arrays and objects inside arrays are rejected.
`J.pair_array Element` provides the standalone pair parser.

[json_coordinates_ex.fut](lib/github.com/diku-dk/monoidal/json_coordinates_ex.fut)
shows a DMI Feature fragment with key-valued `type` strings and a coordinate
pair. UUIDs, timestamps, escaped strings, and general JSON remain unsupported.
`View.SkipOthers Fields {def valid ...}` and `Outer.SkipOthers` let a schema
skip unknown leaves only after validation; known-field failures never fall
back to skipping. Unknown nested objects remain rejected.

Object depth counts the outer object as level one. The existing one-level
`J.array_records` wrapper cannot wrap this depth-two parser. Fixed-length
arrays and key-valued strings are planned separately; no general JSON tree
is constructed. The design and milestones are in
[docs/nested-json.txt](docs/nested-json.txt).

## Test Usage

Run the examples and all regression tests:
```
$ make test
```

Regression sources and their shared helpers live in
`lib/github.com/diku-dk/monoidal/test/`. To typecheck the
suite or run it with the interpreter, use `make test TEST_FLAGS=-t` or
`make test TEST_FLAGS=-i`. Select the multicore backend with
`make test BACKEND=multicore`.

## License

MIT License - see the associated [LICENSE](LICENSE) file.

## References

[1] Martin Elsman. Generic Combinators for Monoid Nesting in Futhark - Towards a
library for data-parallel one-touch queries in constant space. DIKU Technical
Report. Department of Computer Science, University of
Copenhagen. September 2026. [pdf](https://elsman.com/pdf/monoids.pdf)

[2] Oleg Kiselyov. More Fun with Monoids. In Proceedings of the 2026 Symposium
on Functional and Logic Programming. FLOPS 2026. Lecture Notes in Computer
Science, vol 16533. Springer. 2026. [pdf](https://okmij.org/ftp/Algorithms/monoid-fun.pdf)
