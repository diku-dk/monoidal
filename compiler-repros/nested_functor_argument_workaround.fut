module type value = {type t type o val ne:t val obs:t -> o}
module with_obs (M:value) (X:{type o val obs:M.o -> o})
  : value with o=X.o = {
  open M
  type o=X.o
  def obs (x:t):o=X.obs (M.obs x)
}
module Body (E:value with o=i64)=with_obs E {type o=i64 def obs=id}
module Use (E:value with o=i64) = {
  type t=#Wrap E.t
  def ne:t=#Wrap E.ne
  def obs (x:t):i64=match x case #Wrap x -> E.obs x
}
module Wrap (E:value with o=i64) = {
  module B=Body E
  open Use B
}
module E={type t=(i64,i64) type o=i64 def ne:t=(0,1) def obs (x:t):o=x.0}
module R=Wrap E
entry main=R.obs R.ne
