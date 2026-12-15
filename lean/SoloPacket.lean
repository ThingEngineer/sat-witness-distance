import FittedProgram
namespace SatReview.Gen.Hist.VM.Solo
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def headBank (x : Bits) (r : Bank) := x::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def readCode := connect unpackRows (connect serializeCode (Query.transfer 6 0))
def time (s : Nat) := expansionTime s + (serialTime s + (2*s+1))
theorem packet (d : Input) (r : Bank) :
    Runs readCode (waiting (compact d) [] r) (time (restrictedPacket d).length)
      (headBank (restrictedPacket d) r) := by
  let g := classQuery d
  let x := putCNF g []
  have h := classTriples d
  have a := unpackRun g h [] ([]::[]::r)
  have b := serializeRun g h [] ([]::[]::r)
  have u := transferRun (i:=6) (j:=0) (fun X Y => Y::[]::[]::[]::[]::[]::X::[]::[]::[]::r)
    (fun Y => ⟨[Y,[],[],[],[],[]],[]::[]::[]::r,rfl,fun _ => rfl⟩)
    (fun X => ⟨[],[]::[]::[]::[]::[]::X::[]::[]::[]::r,rfl,fun _ => rfl⟩) (rev x []) []
  rw [undo,revLen,List.length_nil,Nat.add_zero] at u
  exact a.thenRun (b.thenRun u)
#print axioms packet
end SatReview.Gen.Hist.VM.Solo
