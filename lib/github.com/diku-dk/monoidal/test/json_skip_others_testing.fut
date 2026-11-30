import "../monoidal_json"
module J=monoidal_json
module Value=J.field {type t=u64} J.nat {def key=J.Key.pack "value" def default=7u64}
module Fields=J.Record.Succ Value J.Record.Zero
module Parsed=J.Record.MakeSkipOthers Fields
module R=Parsed.with_obs {type o=u64 def obs ((v,()):Fields.v)=v}
def query (xs:[]u8) = match R.obs (reduce R.op R.ne (map R.gen xs))
 case #some v -> (true,v)
 case #none -> (false,0u64)
def summary (xs:[]u8) = reduce R.op R.ne (map R.gen xs)
