import "json_shared_testing"
entry main = query
-- ==
-- input { "[{]" } output { false 0u64 0u64 }
-- input { "{\"bravo\":2,\"alpha\":1}" } output { true 1u64 2u64 }
-- input { "{\"alpha\":1,\"bravo\":2,\"alpha\":3}" } output { true 3u64 2u64 }
-- input { "{\"skip1\":1e9999,\"skip2\":-1.25e-9999}" } output { false 0u64 0u64 }
-- input { "{\"alpha\":1,\"skip1\":00}" } output { false 0u64 0u64 }
-- input { "{\"bravo\":-1}" } output { false 0u64 0u64 }
-- input { "{\"alpha\":1,\"unknown\":2}" } output { false 0u64 0u64 }
-- input { "{}" } output { false 0u64 0u64 }
-- input { "{\"skip1\":123456789012345678901234567890,\"skip2\":-1.250000000000000000000000000001}" } output { true 11u64 22u64 }
