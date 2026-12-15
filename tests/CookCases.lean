import CookComplete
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
open SatReview.Gen.Hist.VM.Quotas
open SatReview.Gen.Hist.VM.UnaryCalc
def exampleCodes : List (List Op) := [[],[.stop true],[.push false true 1],[.pop true 1 1 0]]
def main : IO Unit := do
  for c in exampleCodes do
    for t in [0,1] do
      emitListing "table" (Cook.generator ⟨c,⟨0,0⟩,⟨t,0⟩⟩)
