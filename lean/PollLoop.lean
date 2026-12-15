import PollSpace
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {k n s u : Nat} {r : Bank} {w : Bits}
def hits (d : Input) (i k : Nat) (w : Bits) := countFrames (fromSaved d i) k w
theorem low (n a k : Nat) : n+a*(k+1) = n+a+a*k := by
  rw [Nat.mul_succ,Nat.add_comm (a*k),Nat.add_assoc]
theorem high (d : Input) (i s b k : Nat) (x w : Bits) :
    s+b*hits d i (k+1) (packetWord x w) = s+b*bit (fromSaved d i x)+b*hits d i k w := by
  rw [hits,packetWord,popFrame,Nat.mul_add,Nat.add_comm (b*_),Nat.add_assoc]
  rfl
theorem walk (d : Input) (i a b : Nat) (f : Framed k w)
    (h : Cover (Poll.pred d i) (margin d) w k (n+a*k) (s+b*hits d i k w) u r) :
    Forge.Walk (space u) 7 (Poll.unit a b) k (desk (Poll.pred d i) (margin d) w k n s r)
      (desk (Poll.pred d i) (margin d) [] 0 (n+a*k) (s+b*hits d i k w) r) := by
  induction f generalizing n s with
  | nil =>
    rw [Nat.mul_zero]
    exact Forge.Walk.nil _ _ _ _
  | @cons k w x _ ih =>
    let p := Poll.pred d i
    let m := margin d
    have v : Cover p m (packetWord x w) (k+1) n s u r :=
      ⟨h.src,h.dev,h.records,h.left,Nat.le_trans (Nat.le_add_right _ _) h.low,
        Nat.le_trans (Nat.le_add_right _ _) h.high,h.extra⟩
    have t : Good (space u) (Poll.unit a b) (desk p m (packetWord x w) k n s r)
        (desk p m w k (n+a) (s+b*bit (fromSaved d i x)) r) :=
      ⟨Runs.grow (stepOk d i a b x w k n s r) (monotoneClock (step a b).clock (paid v))⟩
    have g := once (Poll.head p m (packetWord x w)) (Roster.ticks k)
      (Roster.ticks n::markers s []::r) t
    rw [low,high] at h
    have z := g.append (ih (n:=n+a) (s:=s+b*bit (fromSaved d i x))
      ⟨h.src,h.dev,(Matrix.divide x w h.records).right,Nat.le_of_succ_le h.left,
        h.low,h.high,h.extra⟩)
    rw [Nat.add_comm 1] at z
    rw [low,high]
    exact z
#print axioms low
#print axioms high
#print axioms walk
end SatReview.Gen.Hist.VM.Poll
