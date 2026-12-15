import YieldWordClip
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def read : Piece := ⟨(fetch 0 1).code,Forge.price (fetch 0 1)⟩
def raw {k : Nat} : Option (Word k) → Bits
  | none => []
  | some v => serialize k (SatReview.extend k v)
theorem readOk {k : Nat} (a : Option (Word k)) (r : Bank) :
    Executes YieldWord.read (SearchRanks.word a::[]::r) ([]::raw a::r) := by
  have p : PairAt 0 1 (fun u v => u::v::r) :=
    ⟨fun v => ⟨[],v::r,rfl,fun _ => rfl⟩,fun u => ⟨[u],r,rfl,fun _ => rfl⟩⟩
  apply Flow.charge (p:=fetch 0 1)
  cases a with
  | some v =>
    let t := serialize k (SatReview.extend k v)
    exact fetchAt p t [] (Matrix.divide t [] (Flow.field (x:=packetWord t []::[]::r) (.head _))).left
  | none =>
    have l : At (fetch 0 1).code 0 (.take 4 4 4 1) := rfl
    exact ⟨(pull4 l [] [] [] [] [] ([]::r)).weaken (Nat.le_add_left 1 _)⟩
#print axioms readOk
end SatReview.Gen.Hist.VM.YieldWord
