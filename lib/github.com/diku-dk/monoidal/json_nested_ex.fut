-- Depth-two numeric objects. No whitespace, strings, or arrays yet.
import "monoidal"
import "monoidal_json"
module M=monoidal
module J=monoidal_json
-- One number parser for every numeric field in every inner view.
module N=J.Nesting J.number
module Position=N.View.Succ {
  type v=f64 def key=J.Key.pack "x" def default=0f64 def get=id
} (N.View.Succ {
  type v=f64 def key=J.Key.pack "y" def default=0f64 def get=id
} N.View.Zero)
module Measurement=N.View.Succ {
  type v=f64 def key=J.Key.pack "value" def default=0f64 def get=id
} (N.View.Succ {
  type v=f64 def key=J.Key.pack "quality" def default=0f64 def get=id
} N.View.Zero)
module Kinds=N.Views.Pair (N.Views.Single Position) (N.Views.Single Measurement)
module Outer=N.Outer Kinds
module Fields=Outer.Scalar {
  type v=f64 def key=J.Key.pack "id" def default=0f64 def get=id
} (Outer.Nested {
  type v=Position.v def key=J.Key.pack "position"
  def default : v = (0f64,(0f64,())) def get=Kinds.left
} (Outer.Nested {
  type v=Measurement.v def key=J.Key.pack "measurement"
  def default : v = (0f64,(0f64,())) def get=Kinds.right
} Outer.Zero))
module Parsed=Outer.Make Fields
module Feature=Parsed.with_obs {
  type o={id:f64,x:f64,y:f64,value:f64,quality:f64}
  def obs ((id,((x,(y,())),((value,(quality,())),()))):Fields.v) : o =
    {id,x,y,value,quality}
}
def parse (xs:[]u8) = Feature.obs (reduce Feature.op Feature.ne (map Feature.gen xs))
-- Entry points stay at the end of examples/tests.
entry main (xs:[]u8) = match parse xs
  case #some r -> (true,r.id,r.x,r.y,r.value,r.quality)
  case #none -> (false,0f64,0f64,0f64,0f64,0f64)
-- ==
-- input { "{\"id\":5,\"position\":{\"x\":12.5,\"y\":3},\"measurement\":{\"value\":8.1,\"quality\":2}}" } output { true 5f64 12.5f64 3f64 8.1f64 2f64 }
-- input { "{\"measurement\":{\"quality\":2,\"value\":8.1},\"id\":5}" } output { true 5f64 0f64 0f64 8.1f64 2f64 }
-- input { "{\"position\":{\"value\":8.1}}" } output { false 0f64 0f64 0f64 0f64 0f64 }
