import "../monoidal"
import "json_array_leaf_testing"
module OuterFields=O.Scalar {
  type v=(u64,u64) def key=J.Key.pack "c" def default=(0u64,0u64)
  def get (x:N.leaf):opt v=match x case #Pair x -> #some x case _ -> #none
} O.Zero
module OuterParser=O.Make OuterFields
entry main (xs:[]u8)=match OuterParser.obs (reduce OuterParser.op OuterParser.ne (map OuterParser.gen xs))
  case #some ((a,b),()) -> (true,a,b) case _ -> (false,0u64,0u64)
-- ==
-- input { "{\"c\":[1,2]}" } output { true 1u64 2u64 }
-- input { "{\"c\":[1,2],\"c\":[3,4]}" } output { true 3u64 4u64 }
-- input { "{\"c\":[1]}" } output { false 0u64 0u64 }
-- input { "{\"c\":[1,2]0}" } output { false 0u64 0u64 }
