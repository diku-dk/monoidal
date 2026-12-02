import "json_shared_testing"
entry main = SharedCheck.splits (==)
-- ==
-- input { "{\"bravo\":2,\"alpha\":1,\"bravo\":3}" } output { true }
-- input { "{\"skip1\":1.2e-34,\"alpha\":1}" } output { true }
-- input { "{\"skip2\":01}" } output { true }
