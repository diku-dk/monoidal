import "json_nested_testing"
module Ignored=N.View.Skip {def key=J.Key.pack "ignore"} A
module Projected=N.View.with_obs Ignored {type o=u64 def obs ((x,()):A.v)=x+1}
module Views=N.Views.Pair (N.Views.Single Projected) (N.Views.Single B)
def value (xs:[]u8)=Shared.obs (reduce Shared.op Shared.ne (map Shared.gen xs))
entry main (key:[]u8) (first:[]u8) (second:[]u8) =
  let key=J.Key.pack key
  let updates=Views.op (Views.field key (value first)) (Views.field key (value second))
  let (a,b)=Views.obs updates
  let (ok,x)=match a case #some x -> (true,x) case _ -> (false,0u64)
  let (valid,y)=match b case #some (x,()) -> (true,x) case _ -> (false,false)
  in (ok,x,valid,y)
-- ==
-- input { "x" "1" "2" } output { true 3u64 false false }
-- input { "x" "bad" "2" } output { false 0u64 false false }
-- input { "x" "true" "false" } output { false 0u64 true false }
-- input { "x" "false" "true" } output { false 0u64 true true }
-- input { "ignore" "bad" "anything" } output { true 8u64 false false }
-- input { "unknown" "1" "2" } output { false 0u64 false false }
