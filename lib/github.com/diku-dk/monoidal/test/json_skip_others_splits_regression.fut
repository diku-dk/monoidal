import "json_skip_others_testing"
entry main (xs:[]u8) =
 let expected=R.obs (summary xs)
 in all id (map (\i -> R.obs (R.op (summary xs[:i]) (summary xs[i:]))==expected)
               (iota (length xs+1)))
-- ==
-- input { "{\"other\":bad,\"value\":12}" } output { true }
-- input { "{\"other\":,\"value\":12}" } output { true }
-- input { "{\"value\":bad,\"other\":5}" } output { true }
