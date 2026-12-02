-- | ignore
-- Shared reduction checks; concrete parsers stay in small test files.
import "../monoidal"
module JsonCheck (P:monoid with i=u8) = {
  def summary (xs:[]u8) = reduce P.op P.ne (map P.gen xs)
  def run (xs:[]u8) = P.obs (summary xs)
  def splits (eq:P.o -> P.o -> bool) (xs:[]u8) =
    let expected = run xs
    in all id (map (\i ->
      eq (P.obs (P.op (summary xs[:i]) (summary xs[i:]))) expected)
      (iota (length xs+1)))
  -- All three-fragment partitions, including empty fragments and identities.
  def laws (eq:P.o -> P.o -> bool) (xs:[]u8) =
    let expected = run xs
    in all id (map (\i -> all id (map (\j ->
      let a = summary xs[:i]
      let b = summary xs[i:j]
      let c = summary xs[j:]
      in eq (P.obs (P.op (P.op a b) c)) expected &&
         eq (P.obs (P.op a (P.op b c))) expected &&
         eq (P.obs (P.op P.ne a)) (P.obs a) &&
         eq (P.obs (P.op a P.ne)) (P.obs a))
      (iota (length xs-i+1) |> map (+i)))) (iota (length xs+1)))
}
