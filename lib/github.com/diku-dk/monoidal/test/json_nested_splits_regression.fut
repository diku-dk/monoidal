import "json_nested_testing"
entry main = splits
-- ==
-- input { "{\"a\":{\"x\":12},\"b\":{\"x\":true}}" } output { true }
-- input { "{\"a\":{\"x\":bad},\"a\":{\"x\":2}}" } output { true }
-- input { "{\"a\":{\"x\":{\"x\":2}}}" } output { true }
-- input { "{\"id\":5}" } output { true }
-- input { "" } output { true }
