import "json_shared_testing"
def summary (s:[]u8) = reduce R.op R.ne (map R.gen s)
entry main (xs:[]u8) =
 let expected=R.obs (summary xs)
 in all id (map (\i -> R.obs (R.op (summary xs[:i]) (summary xs[i:])) == expected)
               (iota (length xs+1)))
-- ==
-- input { "{\"bravo\":2,\"alpha\":1,\"bravo\":3}" } output { true }
-- input { "{\"skip1\":1.2e-34,\"alpha\":1}" } output { true }
-- input { "{\"skip2\":01}" } output { true }
