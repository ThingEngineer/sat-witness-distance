import PollStep
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
inductive Framed : Nat → Bits → Prop where
  | nil : Framed 0 []
  | cons {k : Nat} {w : Bits} (x : Bits) : Framed k w → Framed (k+1) (packetWord x w)
theorem frames (ops : Code) (x : Bits) (n k j : Nat) (b w : Bits) (h : Framed j w) :
    Framed (k+j) (recorded ops x n k b w) := by
  induction k generalizing j b w with
  | zero => rw [Nat.zero_add]; exact h
  | succ k ih =>
    rw [Nat.succ_add,← Nat.add_succ,recorded]
    exact ih (j+1) _ _ (.cons ((execute ops n ⟨0,x,[]⟩ (b.take n)).snd) h)
def space (u : Nat) := (2*(u+1)+1)*14+u
def spaceCost : Budget space :=
  together ((together ((Budget.fixed 2).mul (together Budget.size (Budget.fixed 1)))
    (Budget.fixed 1)).mul (Budget.fixed 14)) Budget.size
structure Cover (p m w : Bits) (k n s u : Nat) (r : Bank) : Prop where
  src : p.length ≤ u
  dev : m.length ≤ u
  records : w.length ≤ u
  left : k ≤ u
  low : n ≤ u
  high : s ≤ u
  extra : (VM.pack r).length ≤ u
variable {p m w x : Bits} {k n s u : Nat} {r : Bank}
theorem ticks {j : Nat} (h : j ≤ u) : (Roster.ticks j).length ≤ u+1 := by
  rw [Roster.ticks,markersLen]
  exact Nat.succ_le_succ h
theorem paid (h : Cover p m w (k+1) n s u r) :
    Flow.mass (desk p m w k n s r) ≤ space u := by
  let cells := arena (desk p m w k n s [])
  have hp := Nat.le_trans h.src (Nat.le_succ _)
  have hm := Nat.le_trans h.dev (Nat.le_succ _)
  have hw := Nat.le_trans h.records (Nat.le_succ _)
  have hk := ticks (Nat.le_of_succ_le h.left)
  have hn := ticks h.low
  have hs : (markers s []).length ≤ u+1 := by rw [markersLen]; exact Nat.le_trans h.high (Nat.le_succ _)
  have z : ∀ v, v ∈ cells → v.length ≤ u+1 := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro y hy
    cases hy
  exact Nat.le_trans (Series.rooms cells r z) (Nat.add_le_add_left h.extra _)
#print axioms frames
#print axioms ticks
#print axioms paid
end SatReview.Gen.Hist.VM.Poll
