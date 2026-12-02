import "../monoidal_json"
module J=monoidal_json
module G=J.Record.Fields {type t=()} J.skip_int
module A=G.Succ {def key=J.Key.pack [1u8,132] def default=()} G.Zero
module B=G.Succ {def key=J.Key.pack [2u8,1] def default=()} A
module R=J.Record.Make (J.Record.SuccMany B J.Record.Zero)
entry main (xs:[]u8) = match R.obs (reduce R.op R.ne (map R.gen xs))
 case #some _ -> true case _ -> false
-- ==
-- input { "{}" } error: .*
