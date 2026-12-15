import TMCallLanguages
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
def main : IO Unit := do
  let a : Cmd := .inspect false (.left,1) (.right none,2) (.stay (some false),3)
  let b : Cmd := .inspect true (.stay (some true),4) (.right none,5) (.left,4)
  for c in ([[],[.halt true],[.halt false],[.toss 1 9,.halt true],
    [a,b,.toss 3 1,.halt false,.halt true],
    [.toss 1 2,.inspect false (.left,3) (.left,3) (.left,3),.halt true,
     .inspect false (.stay (some true),2) (.left,3) (.left,3)]] : List TapeTM.Table) do
    emitListing "return" (TMCall.emit c)
    emitListing "decide" (TMCall.judge c)
  for n in List.range 5 do
    for t in List.range 7 do
      IO.println ("T " ++ toString n ++ " " ++ toString t ++ " " ++ toString (TMCall.fullTime n t)
        ++ " " ++ toString (TMCall.fee n t+1))
