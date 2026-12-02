-- | ignore
-- Minimal integration fixture for array/object boundary laws.
import "../monoidal"
import "../monoidal_json"
module J=monoidal_json
module Shared={
  type i=u8 type t=() type o=()
  def ne=() def gen (_:i)=() def op (_:t) (_:t)=() def obs (_:t)=()
}
module E={open J.nat type v=u64}
module N=J.NestingArrays Shared E
module InnerFields=N.View.Succ {
  type v=(u64,u64) def key=J.Key.pack "c" def default=(0u64,0u64)
  def get (x:N.leaf):opt v=match x case #Pair x -> #some x case _ -> #none
} N.View.Zero
module Inner=N.Views.Single InnerFields
module O=N.Outer Inner
module Fields=O.Nested {
  type v=InnerFields.v def key=J.Key.pack "g" def default=((0u64,0u64),())
  def get=id
} O.Zero
module R=O.Make Fields

-- One dynamic loop shares the large op across folding and law checks.
-- This avoids separate large operator call sites for those two phases.
def partition_laws (xs:[]u8) (i:i64) (j:i64) =
  let (_,_,_,_,_,valid)=
    loop (a,b,c,left,right,valid)=(R.ne,R.ne,R.ne,R.ne,R.ne,true)
      for step < length xs+6 do
      let reading=step < length xs
      let k=step-length xs
      let (x,y)=if reading then
          (if step<i then a else if step<j then b else c,R.gen xs[step])
        else if k==0 then (a,b) else if k==1 then (b,c)
        else if k==2 then (left,c) else if k==3 then (a,right)
        else if k==4 then (R.ne,a) else (a,R.ne)
      let next=R.op x y
      let valid=valid && (if !reading && k>=3 then
        R.obs next==R.obs (if k==3 then left else a) else true)
      in (if reading && step<i then next else a,
          if reading && step>=i && step<j then next else b,
          if reading && step>=j then next else c,
          if !reading && (k==0 || k==2) then next else left,
          if !reading && (k==1 || k==3) then next else right,valid)
  in valid
