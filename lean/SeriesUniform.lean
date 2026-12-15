import SeriesGrowth
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Cover (a : JobH) (g f : Bits) (r : Bank) (s : Nat) : Prop where
  finalTape : (traceH a g a.maps.length).length ≤ s
  rank : (Trial.pack a.x.reverse []).length ≤ s
  width : a.n+1 ≤ s
  history : (encoded a 0).length ≤ s
  source : f.length ≤ s
  rest : (VM.pack r).length ≤ s

def bound (s : Nat) := s + K s + ((2*K s+1)*s+1)
theorem ample (s : Nat) : s+1 ≤ bound s :=
  Nat.add_le_add (Nat.le_add_right _ _) (Nat.succ_le_succ (Nat.zero_le _))

variable {n L s : Nat} {a : JobH} {g : Bits} {f : CNF n} {r : Bank}
theorem rankFits (h : Valid a g f L) (b : Cover a g (putCNF f []) r s)
    {k : Nat} (l : k ≤ a.maps.length) :
    (Trial.pack (part a k).value.reverse []).length ≤ bound s := by
  cases k with
  | zero => exact Nat.le_trans b.rank (Nat.le_trans (Nat.le_succ _) (ample s))
  | succ j =>
    have u := (invariant h (j+1)).frame
    have t : (part a (j+1)).next ≤ s :=
      Nat.le_trans u.written (Nat.le_trans (monotoneTape a g l) b.finalTape)
    have v := Bypass.boundPack (readyRev (partReady h j))
    have e : (part a (j+1)).value.reverse.length = a.n+1 := (revLength _ []).trans u.exactLength
    rw [e] at v
    exact Nat.le_trans v (Nat.le_trans
      (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (kMono t))) b.width)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _)))
#print axioms ample
#print axioms rankFits
end SatReview.Gen.Hist.VM.Series
