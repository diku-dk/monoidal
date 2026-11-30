import "json_succskip_testing"
entry main (xs:[]u8) =
 let expected=R.obs (summary xs)
 in all id (map (\i -> R.obs (R.op (summary xs[:i]) (summary xs[i:]))==expected)
                (iota (length xs+1)))
-- ==
-- input { "{\"ignore\":bad,\"value\":12}" } output { true }
-- input { "{\"ignore\":,\"value\":12}" } output { true }
-- input { "{\"ignore\":bad,}" } output { true }
