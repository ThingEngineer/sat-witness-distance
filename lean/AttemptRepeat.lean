import AttemptSpace
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cycleP (m : Program) := Forge.each 11 (Cascade.block (update m))
def judgeP (m : Program) : Piece := ⟨(cycleP m).code,Forge.price (cycleP m)⟩

theorem iterations (m : Program) (x : Bits) (u : Nat) (h : fuel m x ≤ u)
    (k : Nat) (a : Bool) (b z : Bits) (r : Bank) (l : b.length = k*u)
    {D : Nat} (s : Flow.mass (loopBank x (b++z) u a k r) ≤ D) :
    Laps D 11 (Cascade.block (update m)) k (loopBank x (b++z) u a k r)
      (inlet x z u ([a || BoostSAT.judge m u k x b]::[]::r)) := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.zero_mul] at l
    cases b with
    | cons _ _ => cases l
    | nil =>
      cases a <;> exact Forge.done D _ [[],[],z,[],tally u,[],[],[],[],x,[_]] [] r
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm] at l
    have t := (SelfReduce.divide b u (k*u) l).right
    have p : u ≤ b.length := by rw [l]; exact Nat.le_add_right _ _
    have q : u ≤ (b++z).length := by rw [lenCat]; exact Nat.le_trans p (Nat.le_add_right _ _)
    let v := BoostSAT.attempt m x (b.take u)
    have w := decreases x (b++z) u a (a || v) k r
    have e := Nat.le_trans w.left s
    have c := Cascade.charge (updateOk m x (b++z) u a (Roster.ticks k::r) h q) e
    have g := Nat.le_trans w.right e
    rw [Schedule.dropCat b z u p] at g c
    rw [cutPrefix (b:=z) p] at c
    have f := ih (a || v) (b.drop u) t g
    have eq : (a || v || BoostSAT.judge m u k x (b.drop u)) =
        (a || BoostSAT.judge m u (k+1) x b) := by
      unfold BoostSAT.judge
      rw [BoostSAT.any]
      cases a <;> rfl
    rw [eq] at f
    exact Forge.lap [[],[],b++z,[],tally u,[],[],[],[],x,[a]] (Roster.ticks k) r c f

theorem judgeOk (m : Program) (x : Bits) (u : Nat) (h : fuel m x ≤ u)
    (k : Nat) (b z : Bits) (r : Bank) (l : b.length = k*u) :
    Executes (judgeP m) (loopBank x (b++z) u false k r)
      (inlet x z u ([BoostSAT.judge m u k x b]::[]::r)) :=
  Flow.charge (p:=cycleP m) (Forge.finish
    (iterations m x u h k false b z r l (Nat.le_refl _)) (within _ _ _ _ _ _))
#print axioms iterations
#print axioms judgeOk
end SatReview.Gen.Hist.VM.Attempt
