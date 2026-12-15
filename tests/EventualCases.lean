import EventualExact
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM
def main : IO Unit := do
  for n in List.range 7 do
    for l in List.range 6 do
      for x in [[],[false],[true]] do
        let g : CNF n := []
        let y := Patch.select (Direct.report l (putCNF g [])) x
        IO.println (toString n ++ " " ++ toString l ++ " b" ++
          String.mk (y.map (fun v => if v then '1' else '0')))
