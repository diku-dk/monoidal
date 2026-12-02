import "json_array_law_testing"
entry main (xs:[]u8) (i:i64) (j:i64)=partition_laws xs i j
-- ==
-- input { "{\"g\":{\"c\":[1,2]}}" 0i64 0i64 } output { true }
-- input { "{\"g\":{\"c\":[1,2]}}" 0i64 17i64 } output { true }
-- input { "{\"g\":{\"c\":[1,2]}}" 10i64 12i64 } output { true }
-- input { "{\"g\":{\"c\":[1,2]}}" 13i64 15i64 } output { true }
-- input { "{\"g\":{\"c\":[1,2]}}" 3i64 7i64 } output { true }
-- input { "{\"g\":{\"c\":[1,]}}" 10i64 13i64 } output { true }
