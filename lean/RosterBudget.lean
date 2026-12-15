import RosterGrowth
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def limit (s p : Nat) :=
  Canopy.envelope s p + ((p+1) + ((2*p+2)*p+1 + (s + K (s+p+p+p*p+p*p))))

theorem room {d s p i j : Nat} {ys : List Nat} (b : 2^j ≤ p) (k : i ≤ s)
    (t : (Mask.table ys).length ≤ s) (l : ys.length ≤ 2^j) (h : limit s p ≤ d) :
    FitsAll i j d ys := by
  have ca := funded k b
  have top := Nat.le_trans (Nat.le_add_right _ _) h
  have h1 := Nat.le_trans (Nat.le_add_left _ _) h
  have h2 := Nat.le_trans (Nat.le_add_left _ _) h1
  have h3 := Nat.le_trans (Nat.le_add_left _ _) h2
  have w : 2^j+1 ≤ d := Nat.le_trans (Nat.succ_le_succ b)
    (Nat.le_trans (Nat.le_add_right _ _) h1)
  have space : Canopy.Space d j i :=
    ⟨Nat.le_trans ca.count top,Nat.le_trans ca.height top,Nat.le_trans ca.keys top,
      Nat.le_trans ca.copy top⟩
  have capA := Nat.le_trans (rangeBound (2^j)) (Nat.le_trans
    (Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b) 2) b))
    (Nat.le_trans (Nat.le_add_right _ _) h2))
  have capD := Nat.le_trans t (Nat.le_trans (Nat.le_add_right _ _) h3)
  have lo := Nat.le_trans (firstBound j i) (Nat.add_le_add (Nat.add_le_add k b) b)
  have mul := Nat.mul_le_mul b (Nat.le_trans (Nat.le_of_lt (Walsh.expLarge j)) b)
  have a := Nat.add_le_add lo mul
  have z := Nat.le_trans (secondBound j i) a
  have last := Nat.le_trans (Nat.le_add_left _ _) h3
  refine ⟨space,readyNames space w _ _ (Nat.le_of_eq (rangeSize _)) capA ?_,
    readyNames space w _ _ l capD (fun _ _ => rfl),?_,Nat.le_trans (kMono (Nat.add_le_add z mul)) last⟩
  · intro u hu
    have q := sequenceRange (2^j) u (by rw [rangeSize]; exact hu)
    rw [Nat.zero_add] at q
    exact q
  · exact Nat.le_trans (kMono (Nat.le_trans a (Nat.le_add_right _ _))) last
#print axioms room
end SatReview.Gen.Hist.VM.Roster
