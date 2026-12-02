-- | Schema-directed queries over deliberately restricted JSON fragments.
-- This layer adds quoted keys, statically specified records, and arrays of records to
-- monoidal. It constructs no general JSON value or syntax tree.
--
-- JSON-facing quoted keys are nonempty sequences of ASCII letters, digits, or
-- underscores, with no explicit length bound. No
-- escapes or whitespace are supported. Record.Make remains flat; Nesting
-- supports two object levels; NestingArrays additionally supports fixed pairs. Value syntax and
-- range checks are determined by the user-supplied total field parsers:
-- in particular, nat_try accepts leading zeros and wraps on overflow, so
-- selecting it does not provide strict JSON-number validation.
-- Records must contain at least one known field. Missing fields use supplied
-- defaults, duplicates take the last value, and malformed fields fail.
-- Keys use 32-bit hashes and powers: unknown keys normally fail, but a hash
-- collision can alias a configured key. Schema collisions are rejected.
-- Empty arrays of records are valid; fixed-pair arrays require two elements. Parsing failure is distinct from input filtering.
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

-- | A record interpretation over an already-parsed value bundle.
local module type object_view = {
  type k
  type values
  type v
  type update
  val empty:update
  val merge:update -> update -> update
  val finish:update -> v
  val select:k -> values -> opt update
  val contains:k -> bool
  val distinct:bool
}
-- | Several independent interpretations of the same inner field stream.
local module type object_views = {
  type k
  type values
  type t
  type v
  val ne:t
  val bad:t
  val op:t -> t -> t
  val field:k -> values -> t
  val obs:t -> v
  val distinct:bool
}
local module type nesting = {
  type k
  type shared

    module View : {
      module Zero : object_view with k=k with values=shared with v=()
      -- | Add a primitive field; get selects/validates its shared interpretation.
      module Succ : (F:{type v val key:k val default:v val get:shared -> opt v}) ->
        (R:object_view with k=k with values=shared) ->
        object_view with k=k with values=shared with v=(F.v,R.v)
      -- | Recognise and discard a primitive field without validating its value.
      -- Retains structural checks; adds no output slot or parser state.
      module Skip : {val key:k} ->
        (R:object_view with k=k with values=shared) ->
        object_view with k=k with values=shared with v=R.v
      -- | Discard unknown leaves only when valid accepts their parsed value.
      -- Known keys always use their declared parser; malformed known values fail.
      module SkipOthers : (R:object_view with k=k with values=shared) ->
        {val valid:shared -> bool} -> object_view with k=k with values=shared with v=R.v
      module with_obs : (R:object_view with k=k with values=shared) ->
        (F:{type o val obs:R.v -> o}) ->
        object_view with k=k with values=shared with v=F.o
    }
    module Views : {
      -- | Failures belong to an individual view until the parent key selects it.
      module Single : (R:object_view with k=k with values=shared) ->
        object_views with k=k with values=shared with v=opt R.v
      -- | Combine views, not byte parsers. Pair may be nested for more layouts.
      module Pair : (A:object_views with k=k with values=shared) ->
        (B:object_views with k=k with values=shared) -> {
          include object_views with k=k with values=shared with v=(A.v,B.v)
          val left:v -> A.v
          val right:v -> B.v
        }
    }
    module Outer : (Inner:object_views with k=k with values=shared) -> {
      type values
      module Zero : object_view with k=k with values=values with v=()
      module Scalar : (F:{type v val key:k val default:v val get:shared -> opt v}) ->
        (R:object_view with k=k with values=values) ->
        object_view with k=k with values=values with v=(F.v,R.v)
      -- | Bind a completed inner view to its outer key. get selects that view.
      module Nested : (F:{type v val key:k val default:v val get:Inner.v -> opt v}) ->
        (R:object_view with k=k with values=values) ->
        object_view with k=k with values=values with v=(F.v,R.v)
      -- | Discard validated unknown leaves; unknown objects still fail.
      module SkipOthers : (R:object_view with k=k with values=values) ->
        {val valid:shared -> bool} -> object_view with k=k with values=values with v=R.v
      -- | Nonempty outer record. Unknown keys fail; malformed duplicates remain
      -- failures. Missing fields use defaults; third-level objects are rejected.
      -- The body supports inner objects, but the existing one-level array_records
      -- wrapper cannot wrap this parser. Parse individual records for now.
      module Make : (R:object_view with k=k with values=values) -> {
        include record_parser with v=R.v
        module with_obs : (F:{type o val obs:R.v -> o}) -> record_parser with v=F.o
      }
    }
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
  -- | Syntax-only decimal numbers: -?(0|[1-9][0-9]*)(\.[0-9]+)?.
  -- No exponents. Integers are accepted too; no range, precision, or length bound.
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

  -- | Two object levels, with one shared primitive parser bundle.
  -- Each view selects from Shared.o; different views do not duplicate Shared.t.
  -- Restricted byte syntax as for flat records; quoted_key supports key-valued strings.
  module Nesting : (Shared:u8monoid) ->
    nesting with k=Key.t with shared=Shared.o
  -- | Experimental: as Nesting, with atomic arrays of two primitive elements.
  -- Native compilation of large nested instances can still be substantial.
  -- Shared parses non-array leaves; Element parses each array element.
  -- Array nesting, objects inside arrays, whitespace and escapes are rejected.
  module NestingArrays : (Shared:u8monoid) ->
    (Element:{type v include u8monoid with o=opt v}) -> {
      type leaf = #Scalar Shared.o | #Pair (Element.v,Element.v) | #Invalid
      include nesting with k=Key.t with shared=leaf
    }
  -- | Exactly two primitive elements enclosed by brackets, separated by comma.
  module pair_array : (Element:{type v include u8monoid with o=opt v}) ->
    u8monoid with o=opt (Element.v,Element.v)

  -- | Aggregate compact records separated by LF bytes. Requires at least one
  -- record, with no trailing newline or blank lines; CRLF is not normalised.
  -- Any malformed record fails the result, even if Aggregate filters it out.
  -- Works with flat or nested record parsers; no body parser is required.
  -- R must reject empty input and raw LF within a record.
  module newline_records :
    (R:{type v include u8monoid with o=opt v}) ->
    (Aggregate:monoid with i=R.v) ->
    u8monoid with o=opt Aggregate.o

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

  -- Transition monoid for the decimal DFA. States are start, minus,
  -- zero, integer, dot, fraction; 6 is an implicit absorbing dead state.
  -- Four four-bit images fit in u16 for integers; six fit in u32 for floats.
  -- A fragment stores its action on EVERY state, not just its initial state.
  local module SkipNumber (W:integral) (D:{val floating:bool}) = {
    type t = W.t
    local def states : i64 = if D.floating then 6 else 4
    type i = u8
    type o = opt ()
    local def at (x:t) (s:u8) : u8 =
      let shift=W.i64 (4*i64.u8 s)
      in if i64.u8 s < states then u8.i64 (W.to_i64 W.((x >> shift) & i64 15)) else 6
    def ne : t = W.u64 (if D.floating then 0x543210 else 0x3210)
    def op (x:t) (y:t) : t =
      #[unroll] loop acc=W.i64 0 for j < states do
        let v=W.i64 (i64.u8 (at y (at x (u8.i64 j))))
        let shift=W.i64 (4*j)
        in W.(acc | (v << shift))
    local def next (s:u8) (c:u8) : u8 =
      let digit = c >= '0' && c <= '9'
      let nonzero = c >= '1' && c <= '9'
      in match s
      case 0 -> if c == '-' then 1 else if c == '0' then 2 else if nonzero then 3 else 6
      case 1 -> if c == '0' then 2 else if nonzero then 3 else 6
      case 2 -> if D.floating && c == '.' then 4 else 6
      case 3 -> if digit then 3 else if D.floating && c == '.' then 4 else 6
      case 4 -> if digit then 5 else 6
      case 5 -> if digit then 5 else 6
      case _ -> 6
    def gen (c:i) : t =
      #[unroll] loop acc=W.i64 0 for j < states do
        let v=W.i64 (i64.u8 (next (u8.i64 j) c))
        let shift=W.i64 (4*j)
        in W.(acc | (v << shift))
    def obs (x:t) : o =
      let s = at x 0
      in if s == 2 || s == 3 || (D.floating && s == 5)
         then #some () else #none
  }
  module skip_int = SkipNumber u16 {def floating=false}
  module skip_float = SkipNumber u32 {def floating=true}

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

  local module ViewBuilder (X:{type values}) = {
    module Zero = {
      type k=Key.t type values=X.values type v=() type update=()
      def empty=()
      def merge (_:update) (_:update)=()
      def finish (_:update)=()
      def select (_:k) (_:values) : opt update = #none
      def contains (_:k)=false
      def distinct=true
    }
    module Succ (F:{type v val key:Key.t val default:v
                   val get:X.values -> opt v})
                (R:object_view with k=Key.t with values=X.values) = {
      type k=Key.t type values=X.values
      type v=(F.v,R.v) type update=(opt F.v,R.update)
      def empty : update = (#none,R.empty)
      def merge (a:update) (b:update) : update =
        (match b.0 case #none -> a.0 case x -> x, R.merge a.1 b.1)
      def finish (x:update) : v =
        (match x.0 case #none -> F.default case #some v -> v,R.finish x.1)
      def contains (key:k)=Key.equal key F.key || R.contains key
      def distinct=R.distinct && !R.contains F.key
      def select (key:k) (values:values) : opt update =
        if Key.equal key F.key then match F.get values
          case #some x -> #some (#some x,R.empty)
          case #none -> #none
        else match R.select key values
          case #some x -> #some (#none,x)
          case #none -> #none
    }
    module Skip (F:{val key:Key.t})
                (R:object_view with k=Key.t with values=X.values) = {
      open R
      def select (key:k) (values:values) : opt update =
        if Key.equal key F.key then #some R.empty else R.select key values
      def contains (key:k)=Key.equal key F.key || R.contains key
      def distinct=R.distinct && !R.contains F.key
    }
    module SkipOthers (R:object_view with k=Key.t with values=X.values)
      (P:{val valid:X.values -> bool}) = {
      type k=R.k type values=R.values type v=R.v type update=R.update
      def empty=R.empty def merge=R.merge def finish=R.finish
      def contains=R.contains def distinct=R.distinct
      def select (key:k) (x:values):opt update =
        if R.contains key then R.select key x
        else if P.valid x then #some R.empty else #none
    }
    module with_obs (R:object_view with k=Key.t with values=X.values)
      (F:{type o val obs:R.v -> o}) = {
      open R
      type v=F.o
      def finish (x:update) = F.obs (R.finish x)
    }
  }
  local module ViewState (R:object_view with k=Key.t) = {
    type k=Key.t type values=R.values
    type t=opt R.update type v=opt R.v
    def ne : t = #some R.empty
    def bad : t = #none
    def op (a:t) (b:t) : t = match (a,b)
      case (#some a,#some b) -> #some (R.merge a b)
      case _ -> #none
    def field=R.select
    def obs (x:t) : v = match x
      case #some x -> #some (R.finish x)
      case #none -> #none
    def distinct=R.distinct
  }
  -- Shared syntax layer. It parses keys/values once, then dispatches fields
  -- to an update monoid. Non-byte tokens are atomic nested values.
  local module RecordBody
    (X:{type i val byte:i -> opt u8})
    (Keys:monoid with i=X.i with o=opt Key.t)
    (Values:monoid with i=X.i)
    (S:{type t type o val ne:t val op:t -> t -> t val bad:t
        val field:Key.t -> Values.o -> t val obs:t -> o}) = {
    local module Pair = M.delim_prod Keys Values
    local module Field = M.with_gen Pair {
      type i = X.i
      def gen (c:i) : Pair.i = match X.byte c
        case #some ':' -> #Del ':'
        case _ -> #E c
    }
    local module Updates = {
      type t = S.t
      type i = del Field.o
      type o = S.o
      def ne = S.ne
      def op = S.op
      def gen (x:i) : t = match x
        case #Del _ -> ne
        case #E (#some (#some key,value)) -> S.field key value
        case _ -> S.bad
      def obs = S.obs
    }
    local module Chunks = M.chunk Field Updates {def del_ign (_:u8)=false}
    open M.with_gen Chunks {
      type i = X.i
      def gen (c:i) : Chunks.i = match X.byte c
        case #some ',' -> #Del ','
        case _ -> #E c
    }
  }
  local module ByteInput = {type i=u8 def byte (c:i) : opt u8 = #some c}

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
      local module State = {
        type t = opt R.update
        type o = opt v
        def ne : t = #some R.empty
        def bad : t = #none
        def field = R.select
        def op (x:t) (y:t) : t = match (x,y)
          case (#some a,#some b) -> #some (R.merge a b)
          case _ -> #none
        def obs (x:t) : o = match x
          case #some a -> #some (R.finish a)
          case #none -> #none
      }
      local module Bytes = RecordBody ByteInput quoted_key R.Values State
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

  -- Homogeneous delim_prod: before the comma both interpretations coincide.
  local module PairBody (Element:{type v include u8monoid with o=opt v}) = {
    type t=#No Element.t | #One (Element.t,Element.t) | #Fail
    type i=u8 type o=opt (Element.v,Element.v)
    def ne:t=#No Element.ne
    def gen (c:i):t=if c==',' then #One (Element.ne,Element.ne)
                   else #No (Element.gen c)
    def op (x:t) (y:t):t=match (x,y)
      case (#Fail,_) -> #Fail case (_,#Fail) -> #Fail
      case (#One _,#One _) -> #Fail
      case _ ->
        let a=match x case #No a -> a case #One (_,a) -> a case _ -> Element.ne
        let b=match y case #No b -> b case #One (b,_) -> b case _ -> Element.ne
        let z=Element.op a b
        in match (x,y)
          case (#No _,#No _) -> #No z
          case (#One (a,_),_) -> #One (a,z)
          case (_,#One (_,b)) -> #One (z,b)
          case _ -> #Fail
    def obs (x:t):o=match x
      case #One (a,b) -> (match (Element.obs a,Element.obs b)
        case (#some a,#some b) -> #some (a,b) case _ -> #none)
      case _ -> #none
  }
  module pair_array (Element:{type v include u8monoid with o=opt v}) = {
    local module Body=PairBody Element
    open M.enclosed {type t=(Element.v,Element.v)} Body
      {def left:u8='[' def right:u8=']'}
  }

  -- Two-state transducer: commas/colons inside brackets are value bytes.
  -- Each path describes the effect of this fragment for one starting state.
  local module ArrayRecordBody
    (X:{type i val byte:i -> opt u8})
    (Keys:monoid with i=X.i with o=opt Key.t)
    (Values:monoid with i=X.i)
    (S:{type t type o val ne:t val op:t -> t -> t val bad:t
        val field:Key.t -> Values.o -> t val obs:t -> o}) = {
    local module Input = {
      type i=(bool,X.i)
      def byte ((outside,x):i):opt u8=if outside then X.byte x else #none
    }
    local module K=M.with_gen Keys {type i=Input.i def gen (x:i)=x.1}
    local module V=M.with_gen Values {type i=Input.i def gen (x:i)=x.1}
    local module Fields=RecordBody Input K V S
    type path=opt (bool,Fields.t)
    type t=(path,path)
    type i=X.i type o=S.o
    def ne:t=(#some (false,Fields.ne),#some (true,Fields.ne))
    local def step (inside:bool) (x:i):path =
      let valid=match X.byte x
        case #some '[' -> !inside
        case #some ']' -> inside
        case #none -> !inside
        case _ -> true
      let next=match X.byte x
        case #some '[' -> true case #some ']' -> false case _ -> inside
      in if valid then #some (next,Fields.gen (!inside,x)) else #none
    def gen (x:i):t=(step false x,step true x)
    local def compose (a:path) (b:t):path=match a
      case #none -> #none
      case #some (inside,a) -> match (if inside then b.1 else b.0)
        case #some (next,b) -> #some (next,Fields.op a b)
        case #none -> #none
    def op (a:t) (b:t):t=(compose a.0 b,compose a.1 b)
    def obs (x:t):o=match x.0
      case #some (false,s) -> Fields.obs s
      case _ -> S.obs S.bad
  }

  -- Primitive parsing is shared across all views in this builder.
  module Nesting (Shared:u8monoid) = {
    type k=Key.t type shared=Shared.o
    module View = ViewBuilder {type values=Shared.o}
    module Views = {
      module Single (R:object_view with k=Key.t with values=Shared.o) = ViewState R
      module Pair (A:object_views with k=Key.t with values=Shared.o)
                  (B:object_views with k=Key.t with values=Shared.o) = {
        type k=Key.t type values=Shared.o
        type t=(A.t,B.t) type v=(A.v,B.v)
        def ne=(A.ne,B.ne)
        def bad=(A.bad,B.bad)
        def op (a:t) (b:t)=(A.op a.0 b.0,B.op a.1 b.1)
        def field (key:k) (values:values)=(A.field key values,B.field key values)
        def obs (x:t) : v = (A.obs x.0,B.obs x.1)
        def distinct=A.distinct && B.distinct
        def left (x:v)=x.0
        def right (x:v)=x.1
      }
    }
    module Outer (Inner:object_views with k=Key.t with values=Shared.o) = {
      local module Tokens = {
        type i=nest u8 (opt Inner.v)
        def byte (c:i) : opt u8 = match c
          case #Raw c -> #some c case _ -> #none
      }
      -- An object is one value, never a continuation of a primitive or key.
      local module Keys = {
        type t=opt quoted_key.t type i=Tokens.i type o=opt Key.t
        def ne : t = #some quoted_key.ne
        def op (a:t) (b:t) : t = match (a,b)
          case (#some a,#some b) -> #some (quoted_key.op a b)
          case _ -> #none
        def gen (c:i) : t = match c
          case #Raw c -> #some (quoted_key.gen c) case _ -> #none
        def obs (x:t) : o = match x
          case #some x -> quoted_key.obs x case _ -> #none
      }
      local module Values = {
        type t=#Empty | #Bytes Shared.t | #Object Inner.v | #Fail
        type i=Tokens.i
        type o=#Scalar Shared.o | #Object Inner.v | #Invalid
        def ne : t = #Empty
        def gen (c:i) : t = match c
          case #Raw c -> #Bytes (Shared.gen c)
          case #Nested (#some x) -> #Object x
          case _ -> #Fail
        def op (a:t) (b:t) : t = match (a,b)
          case (#Empty,x) -> x case (x,#Empty) -> x
          case (#Bytes a,#Bytes b) -> #Bytes (Shared.op a b)
          case _ -> #Fail
        def obs (x:t) : o = match x
          case #Bytes x -> #Scalar (Shared.obs x)
          case #Object x -> #Object x
          case _ -> #Invalid
      }
      type values=Values.o
      local module Builder=ViewBuilder {type values=values}
      module Zero=Builder.Zero
      module Scalar (F:{type v val key:Key.t val default:v
                        val get:Shared.o -> opt v})
                    (R:object_view with k=Key.t with values=values) =
        Builder.Succ {
          type v=F.v def key=F.key def default=F.default
          def get (x:values) : opt v = match x
            case #Scalar x -> F.get x case _ -> #none
        } R
      module SkipOthers (R:object_view with k=Key.t with values=values)
        (P:{val valid:Shared.o -> bool}) = Builder.SkipOthers R {
          def valid (x:values)=match x case #Scalar x -> P.valid x case _ -> false
        }
      module Nested (F:{type v val key:Key.t val default:v
                        val get:Inner.v -> opt v})
                    (R:object_view with k=Key.t with values=values) =
        Builder.Succ {
          type v=F.v def key=F.key def default=F.default
          def get (x:values) : opt v = match x
            case #Object x -> F.get x case _ -> #none
        } R
      module Make (R:object_view with k=Key.t with values=values) = {
        type v=R.v
        local module InnerState = {open Inner type o=Inner.v}
        local module InnerFields=RecordBody ByteInput quoted_key Shared InnerState
        local module InnerBody=M.with_obs InnerFields {
          type o=opt Inner.v
          def obs (x:Inner.v) : o = assert Inner.distinct (#some x)
        }
        local module State = {open ViewState R type o=opt R.v}
        local module OuterBody=RecordBody Tokens Keys Values State
        local module NestedBody=M.objects {type t=Inner.v} {type t=R.v}
          InnerBody OuterBody {def left:u8='{' def right:u8='}'}
        module body = {
          open NestedBody
          def obs (x:t) : o = assert (R.distinct && Inner.distinct) (NestedBody.obs x)
        }
        local module Complete=M.enclosed {type t=v} body {def left:u8='{' def right:u8='}'}
        open Complete
        module with_obs (F:{type o val obs:v -> o}) = {
          type v=F.o
          local module Project = {
            type o=opt v
            def obs (x:opt R.v) : o = match x
              case #some x -> #some (F.obs x) case #none -> #none
          }
          module body=M.with_obs body Project
          open M.with_obs Complete Project
        }
      }
    }
  }

  module NestingArrays (Shared:u8monoid)
    (Element:{type v include u8monoid with o=opt v}) = {
    type leaf=#Scalar Shared.o | #Pair (Element.v,Element.v) | #Invalid
    local module Pair=pair_array Element
    local module Leaves = {
      type i=u8 type o=leaf
      type t=(Shared.t,Pair.t,bool)
      def ne:t=(Shared.ne,Pair.ne,false)
      def gen (c:i):t=(Shared.gen c,Pair.gen c,c=='[' || c==']')
      def op (a:t) (b:t):t=(Shared.op a.0 b.0,Pair.op a.1 b.1,a.2 || b.2)
      def obs (x:t):o=if x.2 then match Pair.obs x.1
        case #some p -> #Pair p case _ -> #Invalid
        else #Scalar (Shared.obs x.0)
    }
    type k=Key.t type shared=Leaves.o
    -- Keep these functors explicit: forwarding ViewBuilder as a whole loses
    -- select definitions in Futhark 0.30.0 nightly's monomorphisation.
    -- See compiler-repros/functor_forwarding.fut for the standalone regression.
    module View = {
      local module B=ViewBuilder {type values=Leaves.o}
      module Zero=B.Zero
      module Succ (F:{type v val key:Key.t val default:v val get:Leaves.o -> opt v})
                  (R:object_view with k=Key.t with values=Leaves.o) = B.Succ F R
      module Skip (F:{val key:Key.t})
                  (R:object_view with k=Key.t with values=Leaves.o) = B.Skip F R
      module SkipOthers (R:object_view with k=Key.t with values=Leaves.o)
        (P:{val valid:Leaves.o -> bool}) = B.SkipOthers R P
      module with_obs (R:object_view with k=Key.t with values=Leaves.o)
        (F:{type o val obs:R.v -> o}) = B.with_obs R F
    }
    module Views = {
      module Single (R:object_view with k=Key.t with values=Leaves.o) = ViewState R
      module Pair (A:object_views with k=Key.t with values=Leaves.o)
                  (B:object_views with k=Key.t with values=Leaves.o) = {
        type k=Key.t type values=Leaves.o
        type t=(A.t,B.t) type v=(A.v,B.v)
        def ne=(A.ne,B.ne)
        def bad=(A.bad,B.bad)
        def op (a:t) (b:t)=(A.op a.0 b.0,B.op a.1 b.1)
        def field (key:k) (values:values)=(A.field key values,B.field key values)
        def obs (x:t) : v = (A.obs x.0,B.obs x.1)
        def distinct=A.distinct && B.distinct
        def left (x:v)=x.0
        def right (x:v)=x.1
      }
    }
    module Outer (Inner:object_views with k=Key.t with values=Leaves.o) = {
      local module Tokens = {
        type i=nest u8 (opt Inner.v)
        def byte (c:i) : opt u8 = match c
          case #Raw c -> #some c case _ -> #none
      }
      -- An object is one value, never a continuation of a primitive or key.
      local module Keys = {
        type t=opt quoted_key.t type i=Tokens.i type o=opt Key.t
        def ne : t = #some quoted_key.ne
        def op (a:t) (b:t) : t = match (a,b)
          case (#some a,#some b) -> #some (quoted_key.op a b)
          case _ -> #none
        def gen (c:i) : t = match c
          case #Raw c -> #some (quoted_key.gen c) case _ -> #none
        def obs (x:t) : o = match x
          case #some x -> quoted_key.obs x case _ -> #none
      }
      local module Values = {
        type t=#Empty | #Bytes Leaves.t | #Object Inner.v | #Fail
        type i=Tokens.i
        type o=#Scalar Leaves.o | #Object Inner.v | #Invalid
        def ne : t = #Empty
        def gen (c:i) : t = match c
          case #Raw c -> #Bytes (Leaves.gen c)
          case #Nested (#some x) -> #Object x
          case _ -> #Fail
        def op (a:t) (b:t) : t = match (a,b)
          case (#Empty,x) -> x case (x,#Empty) -> x
          case (#Bytes a,#Bytes b) -> #Bytes (Leaves.op a b)
          case _ -> #Fail
        def obs (x:t) : o = match x
          case #Bytes x -> #Scalar (Leaves.obs x)
          case #Object x -> #Object x
          case _ -> #Invalid
      }
      type values=Values.o
      local module Builder=ViewBuilder {type values=values}
      module Zero=Builder.Zero
      module Scalar (F:{type v val key:Key.t val default:v
                        val get:Leaves.o -> opt v})
                    (R:object_view with k=Key.t with values=values) =
        Builder.Succ {
          type v=F.v def key=F.key def default=F.default
          def get (x:values) : opt v = match x
            case #Scalar x -> F.get x case _ -> #none
        } R
      module SkipOthers (R:object_view with k=Key.t with values=values)
        (P:{val valid:Leaves.o -> bool}) = Builder.SkipOthers R {
          def valid (x:values)=match x case #Scalar x -> P.valid x case _ -> false
        }
      module Nested (F:{type v val key:Key.t val default:v
                        val get:Inner.v -> opt v})
                    (R:object_view with k=Key.t with values=values) =
        Builder.Succ {
          type v=F.v def key=F.key def default=F.default
          def get (x:values) : opt v = match x
            case #Object x -> F.get x case _ -> #none
        } R
      module Make (R:object_view with k=Key.t with values=values) = {
        type v=R.v
        local module InnerState = {
          open Inner type o=Inner.v
          def field (key:Key.t) (x:leaf):t=match x
            case #Invalid -> Inner.bad case _ -> Inner.field key x
        }
        local module InnerFields=ArrayRecordBody ByteInput quoted_key Leaves InnerState
        local module InnerBody=M.with_obs InnerFields {
          type o=opt Inner.v
          def obs (x:Inner.v) : o = assert Inner.distinct (#some x)
        }
        local module State = {
          local module Base=ViewState R
          open Base type o=opt R.v
          def field (key:Key.t) (x:Values.o):t=match x
            case #Scalar #Invalid -> Base.bad
            case #Invalid -> Base.bad
            case _ -> Base.field key x
        }
        local module OuterBody=ArrayRecordBody Tokens Keys Values State
        local module NestedBody=M.objects {type t=Inner.v} {type t=R.v}
          InnerBody OuterBody {def left:u8='{' def right:u8='}'}
        module body = {
          open NestedBody
          def obs (x:t) : o = assert (R.distinct && Inner.distinct) (NestedBody.obs x)
        }
        local module Complete=M.enclosed {type t=v} body {def left:u8='{' def right:u8='}'}
        open Complete
        module with_obs (F:{type o val obs:v -> o}) = {
          type v=F.o
          local module Project = {
            type o=opt v
            def obs (x:opt R.v) : o = match x
              case #some x -> #some (F.obs x) case #none -> #none
          }
          module body=M.with_obs body Project
          open M.with_obs Complete Project
        }
      }
    }
  }

  module newline_records (R:{type v include u8monoid with o=opt v})
                         (Aggregate:monoid with i=R.v) = {
    local module Updates = {
      type t=opt Aggregate.t
      type i=del (opt R.v)
      type o=opt Aggregate.o
      def ne : t = #some Aggregate.ne
      def gen (x:i) : t = match x
        case #Del _ -> ne
        case #E (#some r) -> #some (Aggregate.gen r)
        case _ -> #none
      def op (a:t) (b:t) : t = match (a,b)
        case (#some a,#some b) -> #some (Aggregate.op a b)
        case _ -> #none
      def obs (x:t) : o = match x
        case #some x -> #some (Aggregate.obs x)
        case #none -> #none
    }
    local module Records=M.chunk R Updates {def del_ign (_:u8)=false}
    open M.with_gen Records {
      type i=u8
      def gen (c:i) : Records.i = if c=='\n' then #Del c else #E c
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
