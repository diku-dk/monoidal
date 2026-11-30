-- | Schema-directed queries over deliberately restricted JSON fragments.
-- This layer adds quoted keys, statically specified records, and arrays of records to
-- monoidal. It constructs no general JSON value or syntax tree.
--
-- JSON-facing quoted keys are nonempty sequences of ASCII letters, digits, or
-- underscores, with no explicit length bound. No
-- escapes, whitespace, or nested containers are supported. Value syntax and
-- range checks are determined by the user-supplied total field parsers:
-- in particular, nat_try accepts leading zeros and wraps on overflow, so
-- selecting it does not provide strict JSON-number validation.
-- Records must contain at least one known field. Missing fields use supplied
-- defaults, duplicates take the last value, and malformed fields fail.
-- Keys use 32-bit hashes and powers: unknown keys normally fail, but a hash
-- collision can alias a configured key. Schema collisions are rejected.
-- Empty arrays are valid. Parsing failure is distinct from input filtering.
import "monoidal"

-- | A monoid whose generator consumes bytes.
local module type u8monoid = monoid with i=u8

-- | A field specification: key, total value parser, and missing-field default.
local module type KeyValue = {
  -- | Key type.
  type k
  -- | Parsed value type.
  type v
  -- | Parse a value; malformed input must produce #none.
  module Val : u8monoid with o=opt v
  -- | Key identifying this field.
  val key : k
  -- | Value used when the field is absent.
  val default : v
}

-- | Abstract hashed keys with no explicit length bound.
local module type Key = {
  type t
  -- | Hash a key constant, with no explicit length bound.
  val pack [n] : [n]u8 -> t
  -- | Compare 32-bit hashes and powers; collisions are possible.
  val equal : t -> t -> bool
  -- | Parse an unquoted key. Reject disallowed bytes;
  -- empty keys are valid. Rejected bytes are not silently discarded.
  module parser : {val pred:u8 -> bool} -> u8monoid with o=opt t
}

-- | Internal schema operations. Updates distinguish absent fields from failure.
local module type record_schema = {
  type k
  type v
  type update
  module Values : u8monoid
  val empty : update
  val merge : update -> update -> update
  val finish : update -> v
  val select : k -> Values.o -> opt update
  val contains : k -> bool
  val distinct : bool
  -- | No configured key satisfies the supplied membership predicate.
  val disjoint : (k -> bool) -> bool
}

-- | A record parser with its body parser available for nesting composition.
-- Keeping the body separate lets the array combinator resolve overloaded
-- commas with parens, without consuming the braces twice.
local module type record_parser = {
  -- | Parsed record value.
  type v
  -- | Parse the fields without their enclosing braces.
  module body : u8monoid with o=opt v
  -- | Parse the complete brace-enclosed record.
  include u8monoid with o=opt v
}

-- | Public interface for schema-directed JSON queries.
-- Parsers return #none on malformed input and #some on success.
module type monoidal_json = {
  -- | Key constants and equality, without exposing their representation.
  module Key : Key
  -- | Unquoted key parser with a caller-supplied character predicate.
  module packed_key : {val pred:u8 -> bool} ->
    u8monoid with o=opt Key.t
  -- | A nonempty quoted ASCII alphanumeric/underscore key; no length bound or escapes.
  module quoted_key : u8monoid with o=opt Key.t
  -- | Unsigned decimal integers. Leading zeros are allowed; overflow wraps.
  -- Empty input, signs, and tokens of 64 or more digits fail.
  module nat : u8monoid with o=opt u64
  -- | Signed decimal numbers with at most 18 digits; no exponent notation.
  -- At least one digit is required on each side of a decimal point, if present.
  module number : u8monoid with o=opt f64
  -- | Exactly true or false; #some false is distinct from failure.
  module bool : u8monoid with o=opt bool

  -- | Syntax-only JSON integers: -?(0|[1-9][0-9]*). No range/length bound.
  module skip_int : u8monoid with o=opt ()
  -- | Syntax-only JSON numbers, including fractions and exponents.
  -- Integers are accepted too. No range, precision, or length bound.
  module skip_float : u8monoid with o=opt ()

  -- | Describe a field using its value type, parser, key, and default.
  module field : (X:{type t}) ->
    (u8monoid with o=opt X.t) ->
    {val key:Key.t val default:X.t} ->
    KeyValue with k=Key.t with v=X.t

  -- | Build a schema inductively, then construct its record parser.
  module Record : {
    -- | Empty schema; the result type is the empty tuple.
    module Zero : record_schema with k=Key.t with v=()
    -- | Prepend a field; results follow schema order as nested tuples.
    module Succ : (A:KeyValue with k=Key.t) ->
      (R:record_schema with k=Key.t) ->
      record_schema with k=Key.t with v=(A.v,R.v)
    -- | Construct a group whose fields all share Val. Defaults and outputs
    -- are nested tuples; adding a field does not add another parser state.
    module Fields : (X:{type t}) -> (u8monoid with o=opt X.t) -> {
      module Zero : record_schema with k=Key.t with v=() with Values.o=opt X.t
      module Succ : {val key:Key.t val default:X.t} ->
        (R:record_schema with k=Key.t with Values.o=opt X.t) ->
        record_schema with k=Key.t with v=(X.t,R.v) with Values.o=opt X.t
    }
    -- | Prepend a whole group (or schema). Its output remains grouped.
    -- Parser state is the product of G.Values and R.Values, once each.
    module SuccMany : (G:record_schema with k=Key.t) ->
      (R:record_schema with k=Key.t) ->
      record_schema with k=Key.t with v=(G.v,R.v)
    -- | Recognise a key but discard its value without lexical validation.
    -- Adds no value-parser state or result slot. Only the existing flat
    -- record structure is checked; malformed and empty values may succeed.
    module SuccSkip : {val key:Key.t} ->
      (R:record_schema with k=Key.t) -> record_schema with k=Key.t with v=R.v
    -- | Parse a nonempty record. Keys may appear in any order; configured
    -- keys must have distinct hashes and powers (asserted, including collisions).
    -- Unknown keys with matching hash and power cannot be distinguished. Invalid values fail.
    module Make : (R:record_schema with k=Key.t) ->
      {include record_parser with v=R.v
       -- | Project successes from both parser views; preserve #none.
       module with_obs : (F:{type o val obs:R.v -> o}) ->
         record_parser with v=F.o}
    -- | Like Make, but discard unknown fields without validating their values.
    -- Known malformed fields still fail. No extra parser state or outputs.
    -- The same flat-record/key syntax and schema-collision checks apply.
    module MakeSkipOthers : (R:record_schema with k=Key.t) ->
      {include record_parser with v=R.v
       module with_obs : (F:{type o val obs:R.v -> o}) ->
         record_parser with v=F.o}
  }

  -- | Parse a bracket-enclosed array and aggregate its records directly.
  -- An empty array returns #some (Aggregate.obs Aggregate.ne).
  module array_records :
    (R:record_parser) ->
    (Aggregate:monoid with i=R.v) ->
    u8monoid with o=opt Aggregate.o
}

-- | Polynomial hash and power modulo 2^32, with no length bound.
-- Valid powers are odd; zero represents absorbing failure.
-- Matching is probabilistic, not a cryptographic comparison of spellings.
module Key : Key = {
  -- (hash, 131^length), both modulo 2^32: exactly eight bytes.
  type t = (u32,u32)
  local def combine ((h,p):t) ((g,q):t) : t =
    if p == 0 || q == 0 then (0,0) else (h*q+g,p*q)
  local def byte (c:u8) : t = (u32.u8 c+1,131)
  def pack [n] (xs:[n]u8) : t = reduce combine (0,1) (map byte xs)
  def equal (x:t) (y:t) = x == y
  module parser (P:{val pred:u8 -> bool}) = {
    type t = (u32,u32)
    type i = u8
    type o = opt (u32,u32)
    def ne : t = (0,1)
    def gen (c:i) : t = if P.pred c then byte c else (0,0)
    def op = combine
    def obs ((h,p):t) : o = if p == 0 then #none else #some (h,p)
  }
}

module monoidal_json = {
  module Key = Key
  local module M = monoidal
  local open monoidal

  -- | Parse a bare key (no dictionary lookup). Characters failing
  -- the supplied predicate cause failure, not omission. Empty keys are valid.
  module packed_key = Key.parser
  local module AnyKey = packed_key {def pred (_:u8) = true}

  -- | Natural-number tokens as u64. Lexical validation only: leading zeros
  -- are allowed, value overflow wraps, and 64 or more digits fail. Rejects
  -- empty input, signs (including -0), fractions, and whitespace.
  module nat = M.nat_try u64

  -- | Restricted decimal numbers as f64: -?[0-9]+(\.[0-9]+)?, at most
  -- 18 digits. Leading zeros are allowed; exponents are not supported.
  -- This is not a validator for the full JSON-number grammar.
  module number = M.decimal_try f64

  -- | Exactly the unquoted lowercase tokens true and false. A parsed false
  -- is #some false; malformed tokens are #none. All JSON-layer parsers
  -- return opt, so their public names do not need a _try suffix.
  module bool = M.with_obs AnyKey {
    type o = opt bool
    def true_key = Key.pack "true"
    def false_key = Key.pack "false"
    def obs (x:opt Key.t) : o = match x
      case #some k ->
        if Key.equal k true_key then #some true
        else if Key.equal k false_key then #some false
        else #none
      case #none -> #none
  }

  -- Transition monoid for the JSON-number DFA. States are start, minus,
  -- zero, integer, dot, fraction, exponent, exponent-sign, exponent-digits;
  -- 9 is an implicit absorbing dead state. Four images fit in u16 for
  -- integers; nine fit in u64 for floats.
  -- A fragment stores its action on EVERY state, not just its initial state.
  local module SkipNumber (W:integral) (D:{val floating:bool}) = {
    type t = W.t
    local def states : i64 = if D.floating then 9 else 4
    type i = u8
    type o = opt ()
    local def at (x:t) (s:u8) : u8 =
      let shift=W.i64 (4*i64.u8 s)
      in if i64.u8 s < states then u8.i64 (W.to_i64 W.((x >> shift) & i64 15)) else 9
    def ne : t = W.u64 (if D.floating then 0x876543210 else 0x3210)
    def op (x:t) (y:t) : t =
      #[unroll] loop acc=W.i64 0 for j < states do
        let v=W.i64 (i64.u8 (at y (at x (u8.i64 j))))
        let shift=W.i64 (4*j)
        in W.(acc | (v << shift))
    local def next (s:u8) (c:u8) : u8 =
      let digit = c >= '0' && c <= '9'
      let nonzero = c >= '1' && c <= '9'
      let exp = D.floating && (c == 'e' || c == 'E')
      in match s
      case 0 -> if c == '-' then 1 else if c == '0' then 2 else if nonzero then 3 else 9
      case 1 -> if c == '0' then 2 else if nonzero then 3 else 9
      case 2 -> if D.floating && c == '.' then 4 else if exp then 6 else 9
      case 3 -> if digit then 3 else if D.floating && c == '.' then 4 else if exp then 6 else 9
      case 4 -> if digit then 5 else 9
      case 5 -> if digit then 5 else if exp then 6 else 9
      case 6 -> if c == '+' || c == '-' then 7 else if digit then 8 else 9
      case 7 -> if digit then 8 else 9
      case 8 -> if digit then 8 else 9
      case _ -> 9
    def gen (c:i) : t =
      #[unroll] loop acc=W.i64 0 for j < states do
        let v=W.i64 (i64.u8 (next (u8.i64 j) c))
        let shift=W.i64 (4*j)
        in W.(acc | (v << shift))
    def obs (x:t) : o =
      let s = at x 0
      in if s == 2 || s == 3 || (D.floating && (s == 5 || s == 8))
         then #some () else #none
  }
  module skip_int = SkipNumber u16 {def floating=false}
  module skip_float = SkipNumber u64 {def floating=true}

  -- | A field description: unquoted key constant, total value parser, default.
  module field (X:{type t}) (M:u8monoid with o=opt X.t)
               (D:{val key:Key.t val default:X.t}) = {
    type k = Key.t
    type v = X.t
    module Val = M
    def key = D.key
    def default = D.default
  }

  local module Identifier = packed_key {
    def pred (c:u8) = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                     (c >= '0' && c <= '9') || c == '_'
  }
  local module KeyBody = M.with_obs Identifier {
    type o = opt Key.t
    def obs (x:opt Key.t) : o = match x
      case #some k -> if Key.equal k (Key.pack "") then #none else #some k
      case _ -> #none
  }

  -- | Parse surrounding quotes and an unescaped identifier key. The bound
  -- applies to the contents, not to the quotes. Observation returns Key.t.
  module quoted_key = M.enclosed {type t=Key.t} KeyBody {
    def left : u8 = '"'
    def right : u8 = '"'
  }

  module Record = {
    module Zero = {
      type k = Key.t
      type v = ()
      type update = ()
      module Values = {
        type t = ()
        type i = u8
        type o = ()
        def ne = ()
        def op (_:t) (_:t) = ()
        def gen (_:i) = ()
        def obs (_:t) = ()
      }
      def empty = ()
      def merge (_:update) (_:update) = ()
      def finish (_:update) = ()
      def select (_:k) (_:Values.o) : opt update = #none
      def contains (_:k) = false
      def distinct = true
      def disjoint (_:k -> bool) = true
    }

    module Succ (A:KeyValue with k=Key.t) (R:record_schema with k=Key.t) = {
      type k = Key.t
      type v = (A.v,R.v)
      type update = (opt A.v,R.update)
      module Values = M.dup {type i=u8} (M.prod A.Val R.Values)
      def empty : update = (#none,R.empty)
      def merge (x:update) (y:update) : update =
        (match y.0 case #none -> x.0 case z -> z, R.merge x.1 y.1)
      def finish (x:update) : v =
        (match x.0 case #some a -> a case #none -> A.default, R.finish x.1)
      def select (key:k) (values:Values.o) : opt update =
        if Key.equal key A.key then
          match values.0
          case #some a -> #some (#some a,R.empty)
          case #none -> #none
        else match R.select key values.1
          case #some rest -> #some (#none,rest)
          case #none -> #none
      def contains (key:k) = Key.equal key A.key || R.contains key
      def distinct = R.distinct && !R.contains A.key
      def disjoint (contains:k -> bool) = !contains A.key && R.disjoint contains
    }

    module Fields (X:{type t}) (Val:u8monoid with o=opt X.t) = {
      module Zero = {
        type k = Key.t
        type v = ()
        type update = ()
        module Values = Val
        def empty = ()
        def merge (_:update) (_:update) = ()
        def finish (_:update) = ()
        def select (_:k) (_:Values.o) : opt update = #none
        def contains (_:k) = false
        def distinct = true
        def disjoint (_:k -> bool) = true
      }
      module Succ (A:{val key:Key.t val default:X.t})
                  (R:record_schema with k=Key.t with Values.o=opt X.t) = {
        type k = Key.t
        type v = (X.t,R.v)
        type update = (opt X.t,R.update)
        -- Deliberately no product here: all keys use this one parser.
        module Values = Val
        def empty : update = (#none,R.empty)
        def merge (x:update) (y:update) : update =
          (match y.0 case #none -> x.0 case z -> z, R.merge x.1 y.1)
        def finish (x:update) : v =
          (match x.0 case #some a -> a case #none -> A.default, R.finish x.1)
        def select (key:k) (value:Values.o) : opt update =
          if Key.equal key A.key then match value
            case #some a -> #some (#some a,R.empty)
            case #none -> #none
          else match R.select key value
            case #some rest -> #some (#none,rest)
            case #none -> #none
        def contains (key:k) = Key.equal key A.key || R.contains key
        def distinct = R.distinct && !R.contains A.key
        def disjoint (contains:k -> bool) = !contains A.key && R.disjoint contains
      }
    }

    module SuccMany (G:record_schema with k=Key.t) (R:record_schema with k=Key.t) = {
      type k = Key.t
      type v = (G.v,R.v)
      type update = (G.update,R.update)
      module Values = M.dup {type i=u8} (M.prod G.Values R.Values)
      def empty : update = (G.empty,R.empty)
      def merge (x:update) (y:update) : update = (G.merge x.0 y.0,R.merge x.1 y.1)
      def finish (x:update) : v = (G.finish x.0,R.finish x.1)
      def select (key:k) (values:Values.o) : opt update =
        if G.contains key then match G.select key values.0
          case #some a -> #some (a,R.empty)
          case #none -> #none
        else match R.select key values.1
          case #some b -> #some (G.empty,b)
          case #none -> #none
      def contains (key:k) = G.contains key || R.contains key
      def distinct = G.distinct && R.distinct && G.disjoint R.contains
      def disjoint (contains:k -> bool) = G.disjoint contains && R.disjoint contains
    }

    module SuccSkip (A:{val key:Key.t}) (R:record_schema with k=Key.t) = {
      type k = Key.t
      type v = R.v
      type update = R.update
      module Values = R.Values
      def empty = R.empty
      def merge = R.merge
      def finish = R.finish
      def select (key:k) (value:Values.o) : opt update =
        if Key.equal key A.key then #some R.empty else R.select key value
      def contains (key:k) = Key.equal key A.key || R.contains key
      def distinct = R.distinct && !R.contains A.key
      def disjoint (contains:k -> bool) = !contains A.key && R.disjoint contains
    }

    module Make (R:record_schema with k=Key.t) = {
      type v = R.v
      local module Pair = M.delim_prod quoted_key R.Values
      local module Field = M.with_gen Pair {
        type i = u8
        def gen (c:u8) : Pair.i = if c == ':' then #Del c else #E c
      }
      local module Fields = {
        type t = opt R.update
        type i = del Field.o
        type o = opt v
        def ne : t = #some R.empty
        def gen (x:i) : t = match x
          case #Del _ -> ne
          case #E (#some (#some key,values)) -> R.select key values
          case _ -> #none
        def op (x:t) (y:t) : t = match (x,y)
          case (#some a,#some b) -> #some (R.merge a b)
          case _ -> #none
        def obs (x:t) : o = match x
          case #some a -> #some (R.finish a)
          case #none -> #none
      }
      local module Chunks = M.chunk Field Fields {def del_ign (_:u8) = false}
      local module Bytes = M.with_gen Chunks {
        type i = u8
        def gen (c:u8) : Chunks.i = if c == ',' then #Del c else #E c
      }
      module body = {
        open Bytes
        def obs (x:t) : o = assert R.distinct (Bytes.obs x)
      }
      local module Enclosed = M.enclosed {type t=v} body {
        def left:u8='{' def right:u8='}'
      }
      local module Complete = {
        open Enclosed
        def obs (x:t) : o = assert R.distinct (Enclosed.obs x)
      }
      open Complete

      -- | Capture both parser views; callers supply only the projection.
      module with_obs (F:{type o val obs:R.v -> o}) = {
        type v = F.o
        local module Project = {
          type o = opt v
          def obs (x:opt R.v) : o = match x
            case #some a -> #some (F.obs a)
            case #none -> #none
        }
        module body = M.with_obs body Project
        open M.with_obs Complete Project
      }
    }
    module MakeSkipOthers (R:record_schema with k=Key.t) = {
      local module WithFallback = {
        open R
        def select (key:k) (values:Values.o) : opt update =
          -- A failed known parser is NOT an unknown key.
          if R.contains key then R.select key values else #some R.empty
      }
      open Make WithFallback
    }
  }

  -- | Parse an array of records, feeding each successful record directly
  -- into Aggregate. Its generator can project/filter inputs before reduction.
  -- Commas inside braces separate fields; outer commas separate records.
  module array_records (R:record_parser) (Aggregate:monoid with i=R.v) = {
    local module Elements = M.separated Aggregate {def delimiter:u8=','}
    local module Objects = M.objects {type t=R.v} {type t=Aggregate.o}
      R.body Elements {def left:u8='{' def right:u8='}'}
    open M.enclosed {type t=Aggregate.o} Objects {def left:u8='[' def right:u8=']'}
  }
}
