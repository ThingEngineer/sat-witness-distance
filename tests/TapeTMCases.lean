import TapeTMRisk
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




def trials : List Code := [[],[.stop true],[.stop false],[.push true true 5],
  [.toss 1 2,.stop true,.stop false],[.push false true 0],
  [.pop false 3 2 1,.stop true,.stop false,.toss 1 2],
  [.push true false 1,.pop true 3 2 4,.toss 3 4,.stop false,.stop true],
  [.push false false 1,.toss 0 2,.pop false 99 3 0,.stop true]]
def words : Nat → List Bits
  | 0 => [[]]
  | i+1 => (words i).map (List.cons false) ++ (words i).map (List.cons true)
def main : IO Unit := do
  for ops in (trials ++ [[.pop false 5 1 2,.push true true 3,.push true false 3,
      .pop true 5 4 6,.push false true 5,.stop true,.stop false]]) do
    IO.println ("P " ++ String.intercalate " " (ops.map encodeOp))
    for t in [0,1,2,3,4,5,6] do
      let m := TapeTM.translate ⟨ops,⟨t,0⟩⟩
      for x in [[],[false],[true,false]] do
        for b in words t do
          for r in [false,true] do
            let a := b.bind (fun v => [r,v])
            let y := TapeTM.result m x a
            IO.println (toString t ++ " " ++ dumpBits x ++ " " ++ dumpBits a ++ " " ++
              toString (bit y.fst) ++ " " ++ dumpBits y.snd)
