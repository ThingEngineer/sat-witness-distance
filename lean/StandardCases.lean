import StandardTheorems
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM
def dump (x : Bits) := "b" ++ String.mk (x.map (fun v => if v then '1' else '0'))
def main : IO Unit := do
  for n in List.range 32 do
    for g in ([[],[[]]] : List (CNF n)) do
      for pair in [false,true] do
        let x := Standard.input pair g
        for y in [[],[true,false,true],x] do
          IO.println (String.intercalate " " [toString n,toString g.length,toString (bit pair),
            dump x,dump y,dump (Resize.fit n y)])
