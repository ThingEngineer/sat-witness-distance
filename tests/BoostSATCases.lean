import BoostSATChance
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM
def tiny : Program := ⟨[.toss 1 2,.stop false,.stop true],⟨2,0⟩⟩
def tapesAt : Nat → List Bits
  | 0 => [[]]
  | n+1 => (tapesAt n).map (List.cons false) ++ (tapesAt n).map (List.cons true)
def main : IO Unit := do
  for u in [2,3,4] do
    for k in [0,1,2,3] do
      IO.println (String.mk ((tapesAt (u*k)).map (fun b =>
        if BoostSAT.judge tiny u k [] b then '1' else '0')))
