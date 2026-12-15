import PatchProof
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




def main : IO Unit := do
  let m : Program := ⟨[.toss 1 2,.stop false,.push false true 1],⟨3,0⟩⟩
  for p in ([⟨[.pop false 1 0 0,.stop true],⟨2,1⟩⟩,
    ⟨[.push false true 1,.stop true],⟨2,0⟩⟩,
    ⟨[.pop false 1 0 0,.push false false 2,.stop true],⟨3,1⟩⟩] : List Program) do
    emitListing "patch" (Patch.work m p).code
  for L in [0,1,2,5] do
    for n in List.range 7 do
      let g : CNF n := []
      IO.println ("R " ++ toString L ++ " " ++ toString n ++ " " ++ dumpBits (Direct.report L (putCNF g [])))
