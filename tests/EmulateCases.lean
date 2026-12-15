import EmulateInterpreter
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




open SatReview.Gen.Hist.VM.TapeTM
def edits : List Edit := [.left,.stay none,.stay (some false),.stay (some true),
  .right none,.right (some false),.right (some true)]
def main : IO Unit := do
  for d in [false,true] do
    for i in List.range 7 do
      let f := fun j => ((edits.get? ((i+j)%7)).getD .left,j+1)
      let c : TapeTM.Table := [.inspect d (f 0) (f 1) (f 2),.halt false,.halt true,.toss 4 2]
      emitListing "TM" (Emulate.program c 0 ⟨132,fun v => if v then 134 else 133⟩)
