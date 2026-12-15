import AttemptUpdate
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def loopBank (x b : Bits) (u : Nat) (a : Bool) (k : Nat) (r : Bank) :=
  inlet x b u ([a]::Roster.ticks k::r)
theorem smaller {x y : Bits} {r s : Bank} (l : x.length ≤ y.length)
    (h : (VM.pack r).length ≤ (VM.pack s).length) :
    (VM.pack (x::r)).length ≤ (VM.pack (y::s)).length := by
  rw [VM.pack,VM.pack,frameLength,frameLength]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)) h

theorem decreases (x b : Bits) (u : Nat) (a v : Bool) (k : Nat) (r : Bank) :
    Flow.mass (loopBank x b u a k r) ≤ Flow.mass (loopBank x b u a (k+1) r) ∧
    Flow.mass (loopBank x (b.drop u) u v k r) ≤ Flow.mass (loopBank x b u a k r) := by
  unfold Flow.mass loopBank inlet arena
  constructor
  · repeat apply smaller (Nat.le_refl _)
    exact smaller (Nat.le_succ _) (Nat.le_refl _)
  · repeat apply smaller (Nat.le_refl _)
    apply smaller (dropAtMost b u)
    repeat apply smaller (Nat.le_refl _)
    exact Nat.le_refl _

theorem within (x b : Bits) (u : Nat) (a : Bool) (k : Nat) (r : Bank) :
    k ≤ Flow.mass (loopBank x b u a k r) := by
  have p : (Roster.ticks k).length ≤ Flow.mass (loopBank x b u a k r) := by
    apply Flow.field
    unfold loopBank inlet
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [Roster.ticks,markersLen] at p
  exact Nat.le_trans (Nat.le_add_right _ _) p
#print axioms smaller
#print axioms decreases
#print axioms within
end SatReview.Gen.Hist.VM.Attempt
