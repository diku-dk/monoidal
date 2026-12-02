import "json_skip_testing"
entry main (xs:[]u8) = Int.laws xs && Float.laws xs
-- ==
-- input { "" } output { true }
-- input { "-0" } output { true }
-- input { "12345" } output { true }
-- input { "-12.34e+56" } output { true }
-- input { "01" } output { true }
-- input { "1e-" } output { true }
-- input { "1e+2" } output { true }
-- input { "1.2.3" } output { true }
-- input { "-12.3456" } output { true }
