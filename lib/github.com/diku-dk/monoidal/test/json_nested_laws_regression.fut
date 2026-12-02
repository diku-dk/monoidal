import "json_nested_testing"
entry main = laws
-- ==
-- input { "{\"a\":{\"x\":1}}" } output { true }
-- input { "{\"b\":{\"x\":true}}" } output { true }
-- input { "{\"a\":{}}" } output { true }
-- input { "{\"a\":1}" } output { true }
-- input { "" } output { true }
