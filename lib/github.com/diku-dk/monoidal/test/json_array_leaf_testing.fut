-- | ignore
import "../monoidal"
import "../monoidal_json"
module J=monoidal_json
module E={open J.nat type v=u64}
module N=J.NestingArrays J.quoted_key E
module Valid={
  def valid (x:N.leaf)=match x
    case #Scalar (#some _) -> true case #Pair _ -> true case _ -> false
}
module InnerFields=N.View.Succ {
  type v=(u64,u64) def key=J.Key.pack "c" def default=(0u64,0u64)
  def get (x:N.leaf):opt v=match x case #Pair x -> #some x case _ -> #none
} (N.View.Succ {
  type v=bool def key=J.Key.pack "t" def default=false
  def get (x:N.leaf):opt v=match x
    case #Scalar (#some k) -> #some (J.Key.equal k (J.Key.pack "Point"))
    case _ -> #none
} N.View.Zero)
module CheckedInner=N.View.SkipOthers InnerFields Valid
module Inner=N.Views.Single CheckedInner
module O=N.Outer Inner
module Fields=O.Nested {
  type v=InnerFields.v def key=J.Key.pack "g" def default=((0u64,0u64),(false,()))
  def get=id
} O.Zero
module CheckedFields=O.SkipOthers Fields Valid
module R=O.Make CheckedFields
def parse (xs:[]u8)=match R.obs (reduce R.op R.ne (map R.gen xs))
  case #some (((a,b),(tag,())),()) -> (true,a,b,tag)
  case _ -> (false,0u64,0u64,false)

