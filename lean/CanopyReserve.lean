import CanopyGenerate
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def reserve := Start.twin 5 10
theorem reserveOk {d : Nat} (g : Bits) (i : Nat) (u m v : Bits) (r : Bank)
    (hu : u.length ≤ d) :
    Good d reserve (g::evenKey i::[]::[]::[]::u::[]::m::[]::v::[]::r) (g::evenKey i::[]::[]::[]::u::[]::m::[]::v::u::r) := by
  have h0 := twinOk (i:=4) (j:=9) (F:=fun U V => evenKey i::[]::[]::[]::U::[]::m::[]::v::V::r)
    ⟨fun V => ⟨[evenKey i,[],[],[]],[]::m::[]::v::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[],U,[],m,[],v],r,rfl,fun _ => rfl⟩⟩
    (u) (g) (hu)
  exact h0

theorem streamBound {k : Nat} (xs : Signals) (h : small k xs) :
    (Grove.stream xs []).length ≤ (2*k+2)*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [Grove.stream,signal,List.length_cons,packetLen,List.length_cons,Nat.mul_succ]
    have b := Nat.succ_le_succ (Nat.add_le_add
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h.left)) (ih h.right))
    rw [Nat.add_comm (2*k+1),← Nat.add_succ] at b
    exact b
#print axioms reserveOk
#print axioms streamBound
end SatReview.Gen.Hist.VM.Canopy
