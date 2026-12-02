import "json_skipped_testing"
entry main = ListedCheck.splits (==)
-- ==
-- input { "{\"ignore\":bad,\"value\":12}" } output { true }
-- input { "{\"ignore\":,\"value\":12}" } output { true }
-- input { "{\"ignore\":bad,}" } output { true }
