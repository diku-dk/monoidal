import "../monoidal_json"
module E={open monoidal_json.number type v=f64}
module P=monoidal_json.pair_array E
entry main (xs:[]u8)=match P.obs (reduce P.op P.ne (map P.gen xs))
  case #some (a,b) -> (true,a,b) case _ -> (false,0f64,0f64)
-- ==
-- input { "[11.5098,56.7169]" } output { true 11.5098f64 56.7169f64 }
-- input { "[-2,3.5]" } output { true -2f64 3.5f64 }
-- input { "[]" } output { false 0f64 0f64 }
-- input { "[1]" } output { false 0f64 0f64 }
-- input { "[1,2,3]" } output { false 0f64 0f64 }
-- input { "[,2]" } output { false 0f64 0f64 }
-- input { "[1,]" } output { false 0f64 0f64 }
-- input { "[1,,2]" } output { false 0f64 0f64 }
-- input { "[1,bad]" } output { false 0f64 0f64 }
-- input { "[[1,2],3]" } output { false 0f64 0f64 }
-- input { "[1,2" } output { false 0f64 0f64 }
-- input { "1,2]" } output { false 0f64 0f64 }
-- input { "[1,2]x" } output { false 0f64 0f64 }
-- input { "[ 1,2]" } output { false 0f64 0f64 }
