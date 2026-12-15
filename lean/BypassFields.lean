import BypassChain
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def volumeB (a : Request) (g : Bits) (r : Bank) := (VM.pack (arena (start a g r))).length

theorem component {x : Bits} {r : Bank} (h : x ∈ r) : x.length ≤ (VM.pack r).length := by
  induction r with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact (frameFits _ _).left
    | tail _ t => exact Nat.le_trans (ih t) (frameFits _ _).right

theorem provided (a : Request) (g : Bits) (r : Bank) :
    let s := volumeB a g r
    g.length ≤ s ∧ (Forge.binary a.qb).length ≤ s ∧ (Trial.pack a.rank []).length ≤ s ∧
    (Forge.binary a.qt).length ≤ s ∧ (Trial.pack a.body []).length ≤ s ∧ widthB a + 1 ≤ s := by
  have u (x : Bits) (h : x ∈ start a g r) : x.length ≤ volumeB a g r :=
    Nat.le_trans (component h) (packedTail [[],[],[],[]] _)
  have v : (Roster.ticks (widthB a)).length = widthB a + 1 := markersLen _ _
  refine ⟨u _ ?_, u _ ?_, u _ ?_, u _ ?_, u _ ?_, Nat.le_trans (Nat.le_of_eq v.symm) (u _ ?_)⟩
  all_goals
    repeat first | exact List.Mem.head _ | apply List.Mem.tail

theorem boundPack {xs : Bus} {d : Nat} (h : Trial.Ready d xs) :
    (Trial.pack xs []).length ≤ (2*d+1)*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [Trial.pack,packetLen,List.length_cons,Nat.mul_succ,Nat.add_comm ((2*d+1)*xs.length)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h x (.head _)).right) 1)
      (ih (fun y hy => h y (.tail _ hy)))
#print axioms component
#print axioms provided
#print axioms boundPack
end SatReview.Gen.Hist.VM.Bypass
