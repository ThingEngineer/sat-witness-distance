import RestrictWrite
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def saveChoice := Forge.fork 10 (fun v => Cascade.block (Write v))
def commitP : Piece := ⟨saveChoice.code,Forge.price saveChoice⟩
def tailBank (n j : Nat) (a s : Bits) (k : Nat) (r : Bank) :=
  unary n []::unary j []::a::s::Roster.ticks k::r
def stateBank (n j : Nat) (a s : Bits) (k u : Nat) (b : Bits) (r : Bank) :=
  PrepareInput b (tally u) (unary n []) (unary j []) a s (Roster.ticks k) r

theorem commitOk (n j : Nat) (a s : Bits) (k u : Nat) (x z : Bits) (v : Bool) (r : Bank) :
    Executes commitP (Attempt.inlet x z u ([v]::[]::tailBank n j a s k r))
      (stateBank n j (v::a) (SelfReduce.unit j v s) k u z r) := by
  apply Flow.charge (p:=saveChoice)
  apply chooseBit [[],[],z,[],tally u,[],[],[],[],x] [] ([]::tailBank n j a s k r)
    v (fun c => Cascade.block (Write c))
  have h := WriteOk v z (tally u) x (unary n []) (unary j []) a s (Roster.ticks k) r
  rw [front] at h
  apply Cascade.charge h
  unfold Flow.mass arena WriteInput Attempt.inlet tailBank
  repeat apply Attempt.smaller (Nat.le_refl _)
  exact Attempt.smaller (Nat.zero_le _) (Nat.le_refl _)
#print axioms commitOk
end SatReview.Gen.Hist.VM.Restrict
