import CutsManuscript
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM.Cuts
def sample (e : Exponent) (n d : Nat) : Bool :=
  decide (d+d ≤ n) || decide ((excess n d).num^(frac e).den ≤
    (excess n d).den^(frac e).den * n^(frac e).num)
def main : IO Unit := do
  for e in ([⟨1,3,by decide,by decide⟩,⟨2,6,by decide,by decide⟩,
    ⟨4,9,by decide,by decide⟩,⟨49,100,by decide,by decide⟩] : List Exponent) do
    for n in List.range 130 do
      IO.println (toString e.a ++ " " ++ toString e.b ++ " " ++ toString n ++ " " ++
        String.mk ((List.range (n+3)).map (fun d => if sample e n d then '1' else '0')))
  for n in List.range 9 do
    IO.println ("p " ++ toString n ++ " " ++ String.mk ((List.range (tapes n+1)).map
      (fun k => if decide ((probability k n).den*2 ≤ (probability k n).num*3) then '1' else '0')))
