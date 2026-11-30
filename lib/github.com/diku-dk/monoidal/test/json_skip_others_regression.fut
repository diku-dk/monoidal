import "json_skip_others_testing"
entry main = query
-- ==
-- input { "{\"other\":garbage}" } output { true 7u64 }
-- input { "{\"other\":}" } output { true 7u64 }
-- input { "{\"other\":01e+}" } output { true 7u64 }
-- input { "{\"value\":5,\"other\":bad,\"value\":9}" } output { true 9u64 }
-- input { "{\"value\":bad,\"other\":anything}" } output { false 0u64 }
-- input { "{\"other\":bad,\"value\":bad}" } output { false 0u64 }
-- input { "{\"value\":}" } output { false 0u64 }
-- input { "{\"other\":{\"value\":5}}" } output { false 0u64 }
-- input { "{\"other\":\"a,b\"}" } output { false 0u64 }
-- input { "{\"other\":x:y}" } output { false 0u64 }
-- input { "{\"other\":x,}" } output { false 0u64 }
-- input { "{\"bad-key\":5}" } output { false 0u64 }
-- input { "{}" } output { false 0u64 }
