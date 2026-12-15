import HeightDepth
namespace SatReview.Gen.Hist.VM.Height
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def side (b : Gen.Block) := b.width+b.width+1
theorem room (b : Gen.Block) : b.width+b.width ≤ square (side b) := by
  have a : 1 ≤ side b := Nat.succ_le_succ (Nat.zero_le _)
  have t := Nat.mul_le_mul_left (side b) a
  rw [Nat.mul_one] at t
  exact Nat.le_trans (Nat.le_succ _) t
variable {n s : Nat} (b : Gen.Block) (g : CNF n)
theorem padded (s : Nat) :
    inputSize g ≤ inputSize (expanded g (parameters s b g)) :=
  Nat.add_le_add (Nat.add_le_add_right (enoughPad n _) 2) (Nat.le_of_eq (mapLen _ _).symm)
theorem rank (p : 0 < s) :
    (initialWide s b g).r ≤ Canopy.height (expanded g (parameters s b g)) (side b) := by
  let f := expanded g (parameters s b g)
  let D := Walsh.dimension (extraFor n (parameters s b g)+1) f.length
  let w := Walsh.addressWidth D
  have h : heightFor s g ≤ w+w := small g f p (padded b g s)
  have e : (initialWide s b g).r = 1+(bitsUsed (parameters s b g)+bitsUsed (parameters s b g)) := rfl
  rw [e,parameters,(repeatShape _ _).right.right,Nat.add_comm 1,← Rank.addProduct,Nat.mul_comm]
  exact Nat.succ_le_succ (Nat.mul_le_mul h (room b))
theorem valid (p : 0 < s) (v : HistoryState)
    (h : Legal (atStage (initialWide s b g) v) (expanded g (parameters s b g))) :
    let d := atStage (initialWide s b g) v
    Series.Valid (Replay.job d) (prefixTape d) (expanded g (parameters s b g)) (side b) :=
  ⟨Replay.before _,rank b g p,Nat.le_of_lt h.room,Replay.tables h.maps⟩
#print axioms room
#print axioms padded
#print axioms rank
#print axioms valid
end SatReview.Gen.Hist.VM.Height
