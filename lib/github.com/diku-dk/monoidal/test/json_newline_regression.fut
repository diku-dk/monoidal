import "../monoidal"
import "../monoidal_json"
module M=monoidal
module J=monoidal_json
module Fields=J.Record.Succ {
  type k=J.Key.t type v=u64
  module Val=J.nat
  def key=J.Key.pack "id"
  def default=0u64
} J.Record.Zero
module TupleRecord=J.Record.Make Fields
module R=TupleRecord.with_obs {type o=u64 def obs (x:Fields.v)=x.0}
module Selected=M.input_filter (M.sum u64) {def pred (x:u64)=x==5}
module Query=J.newline_records R Selected
entry main (xs:[]u8) = match Query.obs (reduce Query.op Query.ne (map Query.gen xs))
  case #some x -> (true,x)
  case #none -> (false,0u64)
-- ==
-- input { "{\"id\":5}" } output { true 5u64 }
-- input { "{\"id\":5}\n{\"id\":2}\n{\"id\":5}" } output { true 10u64 }
-- input { "{\"id\":2}" } output { true 0u64 }
-- input { "{\"id\":2}\n{\"id\":bad}" } output { false 0u64 }
-- input { "" } output { false 0u64 }
-- input { "\n{\"id\":5}" } output { false 0u64 }
-- input { "{\"id\":5}\n" } output { false 0u64 }
-- input { "{\"id\":5}\n\n{\"id\":5}" } output { false 0u64 }
-- input { "{\"id\":5}\r\n{\"id\":5}" } output { false 0u64 }
-- input { "{\"id\":5}{\"id\":5}" } output { false 0u64 }
