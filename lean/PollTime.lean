import PollLoop
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {k n s u : Nat} {r : Bank} {w : Bits}
def input (p m w : Bits) (k : Nat) (r : Bank) := desk p m w k 0 1 r
def cap (a b z : Nat) := z+a*z+(1+b*z)
def capCost (a b : Nat) : Budget (cap a b) :=
  together (together Budget.size ((Budget.fixed a).mul Budget.size))
    (together (Budget.fixed 1) ((Budget.fixed b).mul Budget.size))
theorem bound (d : Input) (i : Nat) (f : Framed k w) : hits d i k w ≤ k := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons x _ ih =>
    rw [hits,packetWord,popFrame]
    exact Nat.add_le_add ih (show bit _ ≤ 1 from by cases fromSaved d i x <;> decide)
theorem fits (d : Input) (i a b : Nat) (r : Bank) (f : Framed k w) :
    Cover (Poll.pred d i) (margin d) w k (0+a*k) (1+b*hits d i k w)
      (cap a b (Flow.mass (Poll.input (Poll.pred d i) (margin d) w k r))) r := by
  let p := Poll.pred d i
  let m := margin d
  let x := Poll.input p m w k r
  let z := Flow.mass x
  have v : z ≤ cap a b z := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have t := Character.marks (k:=k) (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  exact ⟨Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) v,
    Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) v,
    Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) v,Nat.le_trans t v,
    Nat.le_trans (Nat.add_le_add (Nat.zero_le z) (Nat.mul_le_mul_left a t)) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_trans (bound d i f) t)) 1)
      (Nat.le_add_left _ _),
    Nat.le_trans (packedTail (arena (Poll.input p m w k [])) r) v⟩
#print axioms bound
#print axioms fits
end SatReview.Gen.Hist.VM.Poll
