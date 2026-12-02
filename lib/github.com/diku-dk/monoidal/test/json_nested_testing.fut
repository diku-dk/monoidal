-- | ignore
import "../monoidal"
import "../monoidal_json"
import "json_testing"
module M=monoidal
module J=monoidal_json
-- Both interpretations see this ONE primitive parser product.
module Shared=M.dup {type i=u8} (M.prod J.nat J.bool)
module N=J.Nesting Shared
-- The same key has different meanings in different views.
module A=N.View.Succ {
  type v=u64 def key=J.Key.pack "x" def default=7u64
  def get (x:Shared.o)=x.0
} N.View.Zero
module B=N.View.Succ {
  type v=bool def key=J.Key.pack "x" def default=false
  def get (x:Shared.o)=x.1
} N.View.Zero
module Kinds=N.Views.Pair (N.Views.Single A) (N.Views.Single B)
module Outer=N.Outer Kinds
module Fields=Outer.Scalar {
  type v=u64 def key=J.Key.pack "id" def default=0u64
  def get (x:Shared.o)=x.0
} (Outer.Nested {
  type v=A.v def key=J.Key.pack "a" def default:v=(7u64,())
  def get=Kinds.left
} (Outer.Nested {
  type v=B.v def key=J.Key.pack "b" def default:v=(false,())
  def get=Kinds.right
} Outer.Zero))
module Parsed=Outer.Make Fields
module R=Parsed.with_obs {
  type o={id:u64,a:u64,b:bool}
  def obs ((id,((a,()),((b,()),()))):Fields.v) : o = {id,a,b}
}
module Check=JsonCheck R
module BodyCheck=JsonCheck R.body
-- Reuse the same projection in the complete and body interfaces.
def result (x:opt R.v) = match x
  case #some x -> (true,x.id,x.a,x.b)
  case #none -> (false,0u64,0u64,false)

-- Scalar-loop harness: avoid arrays of large sum summaries (a multicore
-- compiler failure in Futhark 0.29.1), and share operator calls to keep
-- compilation manageable. Application regressions use parallel reductions.
def splits (xs:[]u8) =
  loop ok=true for i < length xs+1 do
    let (a,b,whole)=loop (a,b,whole)=(R.ne,R.ne,R.ne) for k < length xs do
      let g=R.gen xs[k]
      let old=if k<i then a else b
      let next=R.op old g
      let whole=R.op whole g
      in if k<i then (next,b,whole) else (a,next,whole)
    in ok && R.obs (R.op a b)==R.obs whole

def partition_laws (xs:[]u8) (i:i64) (j:i64) =
  let (a,b,c)=loop (a,b,c)=(R.ne,R.ne,R.ne) for k < length xs do
    let old=if k<i then a else if k<j then b else c
    let next=R.op old (R.gen xs[k])
    in if k<i then (next,b,c) else if k<j then (a,next,c) else (a,b,next)
  -- Steps 0/1 build ab/bc; 2/3 build (ab)c/a(bc); 4/5 check identities.
  let (_,_,valid)=loop (left,right,valid)=(R.ne,R.ne,true) for step < 6 do
    let (x,y)=if step==0 then (a,b) else if step==1 then (b,c)
      else if step==2 then (left,c) else if step==3 then (a,right)
      else if step==4 then (R.ne,a) else (a,R.ne)
    let next=R.op x y
    let valid=valid && (if step==3 then R.obs next==R.obs left
                       else if step>=4 then R.obs next==R.obs a else true)
    in if step==0 || step==2 then (next,right,valid)
       else if step==1 || step==3 then (left,next,valid)
       else (left,right,valid)
  in valid

def laws (xs:[]u8) =
  loop ok=true for i < length xs+1 do
    loop valid=ok for k < length xs-i+1 do
      valid && partition_laws xs i (i+k)
