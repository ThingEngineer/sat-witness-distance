import ForgeTally
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def moveSigns := shiftWord 4 1 ;; shiftWord 1 0
theorem moveSignsOk {d : Nat} (a : Bits) (r : Bank) (h : a.length ≤ d) :
    Good d moveSigns ([]::[]::[]::[]::a::r) (a::[]::[]::[]::[]::r) := by
  let F := fun u v => []::v::[]::[]::u::r
  have p : PairAt 4 1 F :=
    ⟨fun v => ⟨[[],v,[],[]],r,rfl,fun _ => rfl⟩,
     fun u => ⟨[[]],[]::[]::u::r,rfl,fun _ => rfl⟩⟩
  let G := fun u v => v::u::[]::[]::[]::r
  have q : PairAt 1 0 G :=
    ⟨fun v => ⟨[v],[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun u => ⟨[],u::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  have l : (rev a []).length ≤ d := by rw [revLen,List.length_nil,Nat.add_zero]; exact h
  have u := shiftAt q (rev a []) [] l
  rw [undo] at u
  exact (shiftAt p a [] h).next u
#print axioms moveSignsOk
end SatReview.Gen.Hist.VM.Forge
