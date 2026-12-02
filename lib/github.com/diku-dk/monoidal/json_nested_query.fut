-- Sum selected measurements from compact depth-two objects separated by '\n'.
-- At least one record; no trailing newline. This is not a JSON array parser.
import "monoidal"
import "json_nested_ex"
module M=monoidal
module Sum=M.sum f64
module Project=M.with_gen Sum {type i=Feature.v def gen (r:i)=r.value}
module Selected=M.input_filter Project {
  def pred (r:Feature.v)=r.id==5 && r.quality>=2
}
module Aggregate = {
  type t=opt Selected.t
  type i=del (opt Feature.v)
  type o=opt Selected.o
  def ne : t = #some Selected.ne
  def gen (x:i) : t = match x
    case #Del _ -> ne
    case #E (#some r) -> #some (Selected.gen r)
    case _ -> #none
  def op (a:t) (b:t) : t = match (a,b)
    case (#some a,#some b) -> #some (Selected.op a b)
    case _ -> #none
  def obs (x:t) : o = match x
    case #some x -> #some (Selected.obs x)
    case #none -> #none
}
module Records=M.chunk Feature Aggregate {def del_ign (_:u8)=false}
module Query=M.with_gen Records {
  type i=u8
  def gen (c:i) : Records.i = if c=='\n' then #Del c else #E c
}
entry main (xs:[]u8) = match Query.obs (reduce Query.op Query.ne (map Query.gen xs))
  case #some x -> (true,x)
  case #none -> (false,0f64)
-- ==
-- input { "{\"id\":5,\"measurement\":{\"value\":8.1,\"quality\":2}}\n{\"id\":2,\"measurement\":{\"value\":99,\"quality\":2}}\n{\"measurement\":{\"quality\":3,\"value\":1.9},\"id\":5}" } output { true 10f64 }
-- input { "{\"id\":2,\"measurement\":{\"value\":bad,\"quality\":2}}" } output { false 0f64 }
-- input { "{\"id\":5,\"measurement\":{\"value\":8.1,\"quality\":1}}" } output { true 0f64 }
