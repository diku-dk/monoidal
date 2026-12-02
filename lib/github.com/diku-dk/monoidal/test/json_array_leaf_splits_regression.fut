import "json_array_law_testing"
entry main (xs:[]u8) =
  loop ok=true for i < length xs+1 do
    let (a,b,whole)=loop (a,b,whole)=(R.ne,R.ne,R.ne) for k < length xs do
      let g=R.gen xs[k]
      let old=if k<i then a else b
      let next=R.op old g
      let whole=R.op whole g
      in if k<i then (next,b,whole) else (a,next,whole)
    in ok && R.obs (R.op a b)==R.obs whole

-- ==
-- input { "{\"g\":{\"c\":[1,2]}}" } output { true }
-- input { "{\"g\":{\"c\":[1,]}}" } output { true }
