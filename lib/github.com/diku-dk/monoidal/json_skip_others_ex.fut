-- Ignore unconfigured fields in a JSON-like array query: quoted ASCII alphanumeric/underscore keys (nonempty,
-- with no explicit length bound), no escapes, whitespace, or nested containers. Not full JSON:
-- leading-zero numbers are accepted, and ID arithmetic can wrap.
-- Missing fields default to zero; last duplicate wins; unknown values are ignored.
-- nat_try checks ID digits; IDs are assumed to fit in u64 (overflow wraps).
-- IDs of 64 or more digits fail. decimal_try rejects malformed known scores.
-- All structure, including outer brackets, is handled in a single reduction.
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
  local module Parsed = J.Record.MakeSkipOthers Fields
  open Parsed.with_obs {
    type o = row
    def obs ((id,(score,())):Fields.v) : o = {id,score}
  }
}
module QuotedKey = J.quoted_key

-- Rejected valid records generate the sum's neutral element, zero.
-- Invalid records still fail; separators are checked even for rejected rows.
-- Name the numeric instance to avoid a nightly monomorphisation bug.
module ScoreSum = M.sum f64
module ProjectedScores = M.with_gen ScoreSum {
  type i = Record.v
  def gen (r:i) = r.score
}
module Scores = M.input_filter ProjectedScores {def pred (r:Record.v) = r.id == 5}
module Query = J.array_records Record Scores

def query (xs:[]u8) : opt f64 =
  Query.obs (reduce Query.op Query.ne (map Query.gen xs))

-- Test entry points.
entry main (xs:[]u8) = match query xs
 case #some v -> (true,v)
 case #none -> (false,0f64)
-- ==
-- input { "[{\"id\":5,\"score\":2.5,\"other\":garbage}]" } output { true 2.5f64 }
-- input { "[{\"id\":2,\"score\":bad,\"other\":5}]" } output { false 0f64 }
-- input { "[{\"id\":2,\"score\":2.5,\"other\":bad}]" } output { true 0f64 }
-- input { "[{\"other\":bad,\"score\":3,\"id\":5}]" } output { true 3f64 }
-- input { "[]" } output { true 0f64 }
