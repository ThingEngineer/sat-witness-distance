import DispatchRandom
open SatReview SatReview.Gen SatReview.Gen.Hist SatReview.Gen.Hist.VM

open SatReview.Gen.Names SatReview.Gen.Hist.Iso SatReview.Gen.Hist.VM.Aff

def numbers (l : List Nat) := String.intercalate "," (l.map toString)
def dumpBits (x : Bits) := "b" ++ String.mk (x.map (fun v => if v then '1' else '0'))

def encodeOp : Op → String
  | .stop v => numbers [0,bit v]
  | .push d v j => numbers [1,bit d,bit v,j]
  | .pop d e z o => numbers [2,bit d,e,z,o]
  | .toss z o => numbers [3,z,o]

def encodeIns : Ins → String
  | .halt v => numbers [0,bit v]
  | .put i v j => numbers [1,i,bit v,j]
  | .take i e z o => numbers [2,i,e,z,o]
  | .flip z o => numbers [3,z,o]

def emitListing (name : String) (P : Listing) : IO Unit :=
  IO.println ("L " ++ name ++ " " ++ String.intercalate " " (P.map encodeIns))




open SatReview.Gen.Hist.VM.Query

open SatReview.Gen.Hist.VM.Forge
open SatReview.Gen.Hist.VM.Dispatch
def main : IO Unit := do
  emitListing "finish" Dispatch.finish
  for n in [0,1,3,7] do
    emitListing ("echo"++toString n) (Dispatch.listing (Schedule.Calc.const n) ⟨[.stop true],⟨2,0⟩⟩)
    emitListing ("loop"++toString n) (Dispatch.listing (Schedule.Calc.const n) ⟨[.push false true 0],⟨2,0⟩⟩)
