import "json_skipped_testing"
entry main = OthersCheck.splits (==)
-- ==
-- input { "{\"other\":bad,\"value\":12}" } output { true }
-- input { "{\"other\":,\"value\":12}" } output { true }
-- input { "{\"value\":bad,\"other\":5}" } output { true }
