import DetSeedProgram
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def shift (i j : Nat) : Piece := ⟨Query.transfer i j,(lin 2 1).clock⟩
theorem shiftOk {i j : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F) (a : Bits) :
    Active.RunsOn (shift i j) (F a []) (F [] (rev a [])) := by
  have l : a.length ≤ (VM.pack (F a [])).length := by
    cases h.left [] with
    | intro x e =>
      cases e with
      | intro r v =>
        have e : F a [] = x++(a::r) := v.right a
        rw [e]
        exact Nat.le_trans (frameFits a r).left (packedTail x _)
  exact Runs.grow (movePair h a) (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l))
    ((lin 2 1).covers _))

def enter := Flow.join (shift 0 1) (shift 1 5)
theorem enterOk (x : Bits) (r : Bank) :
    Active.RunsOn enter (x::[]::[]::[]::[]::[]::r) ([]::[]::[]::[]::[]::x::r) := by
  have u : PairAt 0 1 (fun a b => a::b::[]::[]::[]::[]::r) :=
    ⟨fun b => ⟨[],b::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
      fun a => ⟨[a],[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  have v : PairAt 1 5 (fun a b => []::a::[]::[]::[]::b::r) :=
    ⟨fun b => ⟨[[]],[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
      fun a => ⟨[[],a,[],[],[]],r,rfl,fun _ => rfl⟩⟩
  have z := Active.chain (shiftOk u x) (shiftOk v (rev x []))
  rw [undo] at z
  exact z

def leave := Flow.join (shift 4 1) (shift 1 0)
theorem leaveOk (x : Bits) (r : Bank) :
    Active.RunsOn leave ([]::[]::[]::[]::x::r) (x::[]::[]::[]::[]::r) := by
  have u : PairAt 4 1 (fun a b => []::b::[]::[]::a::r) :=
    ⟨fun b => ⟨[[],b,[],[]],r,rfl,fun _ => rfl⟩,
      fun a => ⟨[[]],[]::[]::a::r,rfl,fun _ => rfl⟩⟩
  have v : PairAt 1 0 (fun a b => b::a::[]::[]::[]::r) :=
    ⟨fun b => ⟨[b],[]::[]::[]::r,rfl,fun _ => rfl⟩,
      fun a => ⟨[],a::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  have z := Active.chain (shiftOk u x) (shiftOk v (rev x []))
  rw [undo] at z
  exact z
#print axioms shiftOk
#print axioms enterOk
#print axioms leaveOk
end SatReview.Gen.Hist.VM.DetGuest
