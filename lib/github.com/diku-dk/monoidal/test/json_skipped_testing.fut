-- | ignore
import "json_testing"
import "../monoidal_json"
module J = monoidal_json
module Value = J.field {type t=u64} J.nat {
  def key = J.Key.pack "value"
  def default = 7u64
}
module Fields = J.Record.Succ Value J.Record.Zero
module Listed = J.Record.Make
  (J.Record.SuccSkip {def key=J.Key.pack "ignore"} Fields)
module OthersParser = J.Record.MakeSkipOthers Fields
module Others = OthersParser.with_obs {
  type o = u64
  def obs ((v,()):Fields.v) = v
}
module ListedCheck = JsonCheck Listed
module OthersCheck = JsonCheck Others
-- The tuple pattern also verifies that SuccSkip adds no output slot.
def listed (xs:[]u8) = match ListedCheck.run xs
  case #some (v,()) -> (true,v)
  case #none -> (false,0u64)
def others (xs:[]u8) = match OthersCheck.run xs
  case #some v -> (true,v)
  case #none -> (false,0u64)
