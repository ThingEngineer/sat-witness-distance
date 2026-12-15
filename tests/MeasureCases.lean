import MeasureAdapter
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM
def count (n : Nat) (f : Bits → Bits) :=
  OutputLaw.score n (fun y => readBit y 0) f
def main : IO Unit := do
  let c : Code := [.toss 1 2,.push false true 3,.push false false 3,.toss 0 4,.stop true]
  for t in List.range 9 do
    let m : Program := ⟨c,⟨t,0⟩⟩
    let f := fun b => (run m [] b).snd
    let g := fun b => (TapeTM.result (TapeTM.translate m) [] b).snd
    let n := count (2*t) g
    for u in List.range 4 do
      IO.println (String.intercalate " " ([t,u,count t f,n,
        count (t+u) (Measure.reply m [] id)].map toString))
