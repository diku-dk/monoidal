-- | ignore
import "../monoidal"
import "json_testing"

import "../monoidal_json"
module J = monoidal_json
-- Independent sequential scanner used only as the property-test oracle.
def digit (c:u8) = c >= '0' && c <= '9'
def digits (xs:[]u8) (start:i64) =
  loop j=start while j<length xs && digit xs[j] do j+1
def reference (floating:bool) (xs:[]u8) =
  let n=length xs
  let a=if n>0 && xs[0]=='-' then 1 else 0
  let b=if a<n && xs[a]=='0' then a+1 else digits xs a
  let (c,ok)=if floating && b<n && xs[b]=='.'
             then let j=digits xs (b+1) in (j,j>b+1) else (b,true)
  in b>a && ok && c==n
module Check (P:monoid with i=u8 with o=opt ()) = {
  module Checked = JsonCheck P
  open Checked
  def laws = Checked.laws (==)
  def accept (xs:[]u8) = run xs == #some ()
}
module Int = Check J.skip_int
module Float = Check J.skip_float
