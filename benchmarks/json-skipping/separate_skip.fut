import "../../lib/github.com/diku-dk/monoidal/monoidal"
import "../../lib/github.com/diku-dk/monoidal/monoidal_json"
module M = monoidal
module J = monoidal_json
module Int = M.int_try i64
module Id = J.field {type t=u64} J.nat {def key=J.Key.pack "id" def default=0u64}
module Score = J.field {type t=f64} J.number {def key=J.Key.pack "score" def default=0f64}
module Extra1=J.field {type t=()} J.skip_int {def key=J.Key.pack "aux01" def default=()}
module Extra2=J.field {type t=()} J.skip_int {def key=J.Key.pack "aux02" def default=()}
module Extra3=J.field {type t=()} J.skip_int {def key=J.Key.pack "aux03" def default=()}
module Extra4=J.field {type t=()} J.skip_int {def key=J.Key.pack "aux04" def default=()}
module Fields=J.Record.Succ Id (J.Record.Succ Score (J.Record.Succ Extra1 (J.Record.Succ Extra2 (J.Record.Succ Extra3 (J.Record.Succ Extra4 J.Record.Zero)))))
module Parsed = J.Record.Make Fields
module R = Parsed.with_obs {
 type o = {id:u64,score:f64}
 def obs ((id,(score,_)):Fields.v) : o = {id,score}
}
module Sum = M.sum f64
module Projection = M.with_gen Sum {type i=R.v def gen (r:i)=r.score}
module Scores = M.input_filter Projection {def pred (r:R.v)=r.id==5}
module Query = J.array_records R Scores
entry main (xs:[]u8) = match Query.obs (reduce Query.op Query.ne (map Query.gen xs))
 case #some v -> (true,v)
 case #none -> (false,0f64)
-- ==
-- input { "[{\"id\":5,\"score\":2.5}]" } output { true 2.5f64 }
-- input { "[]" } output { true 0f64 }
-- input { "[{\"aux01\":-123,\"score\":2.5,\"id\":5}]" } output { true 2.5f64 }
-- input { "[{\"id\":2,\"score\":2.5,\"aux01\":bad}]" } output { false 0f64 }
