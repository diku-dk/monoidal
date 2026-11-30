import "../monoidal"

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
  let (d,ok')=if floating && c<n && (xs[c]=='e' || xs[c]=='E')
             then let j=c+1
                  let k=if j<n && (xs[j]=='+' || xs[j]=='-') then j+1 else j
                  let z=digits xs k in (z,z>k)
             else (c,true)
  in b>a && ok && ok' && d==n
module Check (P:monoid with i=u8 with o=opt ()) = {
  def summary (xs:[]u8) = reduce P.op P.ne (map P.gen xs)
  def accept (xs:[]u8) = P.obs (summary xs) == #some ()
  def splits (xs:[]u8) =
    all id (map (\i -> all id (map (\j ->
      let a=summary xs[:i]
      let b=summary xs[i:j]
      let c=summary xs[j:]
      let result=P.obs (summary xs)
      in P.obs (P.op (P.op a b) c)==result &&
         P.obs (P.op a (P.op b c))==result &&
         P.obs (P.op P.ne a)==P.obs a && P.obs (P.op a P.ne)==P.obs a)
      (iota (length xs-i+1) |> map (+i)))) (iota (length xs+1)))
}
module Int = Check J.skip_int
module Float = Check J.skip_float
