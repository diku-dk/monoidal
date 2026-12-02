import "json_skipped_testing"
entry main = listed
-- ==
-- input { "{\"ignore\":garbage}" } output { true 7u64 }
-- input { "{\"ignore\":}" } output { true 7u64 }
-- input { "{\"ignore\":01e+}" } output { true 7u64 }
-- input { "{\"ignore\":false,\"value\":5,\"ignore\":,\"value\":9}" } output { true 9u64 }
-- input { "{\"value\":bad,\"ignore\":anything}" } output { false 0u64 }
-- input { "{\"unknown\":5}" } output { false 0u64 }
-- input { "{\"ignore\":{\"value\":5}}" } output { false 0u64 }
-- input { "{\"ignore\":\"a,b\"}" } output { false 0u64 }
-- input { "{\"ignore\":x:y}" } output { false 0u64 }
-- input { "{\"ignore\":x,}" } output { false 0u64 }
-- input { "{}" } output { false 0u64 }
