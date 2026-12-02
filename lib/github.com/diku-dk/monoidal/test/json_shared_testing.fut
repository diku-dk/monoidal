-- | ignore
import "json_testing"
import "../monoidal_json"
module J=monoidal_json
module N=J.Record.Fields {type t=u64} J.nat
module Extras=N.Succ {def key=J.Key.pack "alpha" def default=11u64}
  (N.Succ {def key=J.Key.pack "bravo" def default=22u64} N.Zero)
module Ignored=J.Record.Fields {type t=()} J.skip_float
module Skips=Ignored.Succ {def key=J.Key.pack "skip1" def default=()}
  (Ignored.Succ {def key=J.Key.pack "skip2" def default=()} Ignored.Zero)
module R=J.Record.Make (J.Record.SuccMany Extras (J.Record.SuccMany Skips J.Record.Zero))
def query (xs:[]u8) = match R.obs (reduce R.op R.ne (map R.gen xs))
 case #some ((a,(b,())),_) -> (true,a,b)
 case #none -> (false,0u64,0u64)

module SharedCheck = JsonCheck R
