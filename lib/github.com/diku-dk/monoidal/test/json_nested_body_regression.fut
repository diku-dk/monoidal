import "json_nested_testing"
entry main (xs:[]u8) = result (BodyCheck.run xs)
-- ==
-- input { "\"a\":{\"x\":12},\"id\":5" } output { true 5u64 12u64 false }
-- input { "\"b\":{\"x\":true}" } output { true 0u64 7u64 true }
-- input { "\"a\":{\"x\":true}" } output { false 0u64 0u64 false }
