import "../monoidal_json"
module J=monoidal_json
module N=J.Nesting J.nat
module Field={type v=u64 def key=J.Key.pack "x" def default=0u64 def get=id}
module A=N.View.Succ Field N.View.Zero
module Inner=N.Views.Single A
module Outer=N.Outer Inner
module Fields=Outer.Scalar Field (Outer.Scalar Field Outer.Zero)
module R=Outer.Make Fields
entry main (xs:[]u8)=match R.obs (reduce R.op R.ne (map R.gen xs)) case #some _ -> true case _ -> false
-- ==
-- input { "{\"x\":1}" } error: .*
