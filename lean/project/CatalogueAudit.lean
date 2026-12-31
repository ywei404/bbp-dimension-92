import Catalogue

/-!
# Exact coefficient export for comparison with the public catalogue

This data-only module is independent of the proofs of both dimensions.
The external audit compares each sparse row after its prefactor is applied.
-/

open BBP.Formal94 BBP.Evaluations BBP.Sevens
set_option maxHeartbeats 8000000
#eval show IO Unit from do
  let ts := (List.finRange 92).map (fun i => (base i, len i, num i))
  let extras := (List.finRange 12).map fun i =>
    let (D,_,L,A) := starBlock i
    (D,L,A)
  for ((b,n,a),i) in (ts ++ extras).zipIdx do
    let xs := (List.range n).filterMap fun k =>
      let v := a (k+1)
      if v = 0 then none else some s!"{k+1}={v.num}/{v.den}"
    IO.println s!"ROW {i+1} {b.num}/{b.den} {n} {String.intercalate "," xs}"
