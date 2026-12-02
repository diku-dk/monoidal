Regression tests
================
Keep tests small both at compilation and execution. Prefer one exported
entry point per file when a parser is large; share definitions through
*_testing.fut rather than copying them. Keep entry points after definitions.

Use explicit examples for known bugs, malformed inputs, numeric boundaries,
field defaults/duplicates, and nesting-depth boundaries. Avoid exhaustive
word enumeration and testing every partition of a complete JSON query.
The parentheses tuple tests use a small independent stack interpreter;
malformed inputs are checked by direct parser entry points expecting errors.

Bounded property tests cover decimal summaries, separated sequences, and
delim_prod associativity. These use #[prop(size(8))], generate small alphabets
from byte values, and retain Futhark's built-in shrinking. Default: 100
candidates per property. To reproduce a run:

  make test TEST_FLAGS='--seed=42 --concurrency=2 --pass-compiler-option=--Werror'

Property testing syntax:
https://futhark.readthedocs.io/en/latest/man/futhark-test.html#property-based-testing

Hash-key properties use #[prop(size(12))]. Explicit tests also cover empty
keys, invalid-character absorption, hash/power arithmetic wraparound, keys
through 4096 bytes, 300-character record fields, and schema collisions.
Key representations remain abstract; both abstraction tests attempt to
construct the actual (u32,u32) representation and must fail to typecheck.

JSON tests
----------
json_primitives_*: Boolean, natural, and number APIs, plus mixed fields.
json_record_*/json_array_count_*: record syntax/defaults, with_obs on the
complete parser and its body, and array aggregation.
json_skip_numbers_*: one shared explicit corpus for integer/decimal skipping,
plus all three-fragment partitions of short examples. json_skip_properties_*
checks both grammars against an independent sequential scanner.
json_shared_*: shared field parsers, defaults, duplicates, and schema collisions.
json_succskip_*/json_skip_others_*: the distinct listed-key and unknown-key
skipping policies. These share a fixture but retain separate compiler units.
json_newline_*: newline-separated aggregation, filtering, failure propagation,
and empty/blank/trailing-line and CRLF rejection.
json_pair_array_*: exactly two primitive elements, syntax and arity failures.
json_array_leaf_*: atomic pair values in nested records, key-valued strings,
validated unknown-field skipping and malformed arrays/escapes. Boundary laws
use json_array_law_testing.fut: one pair-valued inner field keeps compilation
smaller while still exercising arrays inside objects at arbitrary splits.
json_nested_*: shared inner views and depth-two object syntax, defaults,
role-local failures, schema collisions, split consistency, and observed
associativity/identity. json_nested_testing.fut uses scalar loops with reused
operator calls to avoid a Futhark 0.29.1 multicore arrays-of-summaries compiler
failure. These prototype parsers still compile substantially slower than the
flat tests; reducing that cost is part of nesting milestone M6.
json_key_matches_* and keys_*: quoted keys and abstract hash-key behaviour.
record_*: additional schema sizes, numeric instances, and generic combinators.

json_testing.fut supplies reduction, split, and associativity/identity helpers.
Equality is supplied explicitly so the helper also supports abstract outputs.
Keep acceptance cases separate from law checks: a rejected input must still
obey the monoid laws. Large parser instances and assertion-failure cases stay
in separate files to avoid recreating the old multi-entry compilation cost.

Historical timing before the hash-key additions, on the development Mac, Futhark 0.29.1, sequential C, 27 November 2026:
73/73 test files passed, including the three example files.
All 71 runnable test processes completed in less than 0.68 seconds, including
server startup and test-driver communication. Two files expect type errors.
Median successful clean compilation: 1.22 seconds; largest: 20.86 seconds
(monoidal_ex.fut). Complete build/test with two jobs: 93.64 seconds.
These are measurements, not portable timing assertions. Full integration
examples still take longer than one second to compile.
