import CubicTen

/-! Export the coefficient functions in degree_two_catalogue for the independent table check. -/
open BBP.Evaluations BBP.Transform
set_option maxHeartbeats 8000000
#eval show IO Unit from do
  let ts : List (ℚ × ℕ × (ℕ → ℚ)) :=
    [(64,6,coefD1),(16,8,coefD2),(729,12,coefD3),(4096/729,12,coefD4),
     (531441/4096,24,coefD5),(-64,12,coefD6),(-1024,20,d7),(1048576,120,coefD8),
     (1048576,120,coefD9),(1048576,120,coefD10)]
  for ((b,n,a),i) in ts.zipIdx do
    let xs := (List.range n).filterMap fun k =>
      let v := a (k+1)
      if v = 0 then none else some s!"{k+1}={v.num}/{v.den}"
    IO.println s!"ROW {i+1} {b.num}/{b.den} {n} {String.intercalate "," xs}"
