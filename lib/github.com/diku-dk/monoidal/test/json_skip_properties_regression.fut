import "json_skip_testing"
-- Grammar-rich random bytes, checked against the independent scanner.
#[prop(size(20))]
entry main (xs:[]u8) =
  let alphabet="0123456789-eE+.x "
  let text=map (\c -> alphabet[i64.u8 c % length alphabet]) xs
  in Int.accept text==reference false text && Float.accept text==reference true text
-- ==
-- property: main
