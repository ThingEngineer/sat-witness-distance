import ForgePadding
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem paddedOk {d : Nat} (xs : Bus) (l : xs.length ≤ d) (k : Nat) (a : Gen.room xs ≤ k) (v : k ≤ d)
    (h : (ownerBits xs).length ≤ d) (t : Bits) (r : Bank) :
    Good d bucketCode (unsorted xs.length t (ownerBits xs::[]::markers k [false]::r))
      (unsorted xs.length (back (allCycles xs) t) ([]::[]::[]::r)) := by
  let s := back (allCycles xs) t
  let H : Bank := [[],[],[],[],[],[],[],[],[],s,tally xs.length]
  let J := binary (k)
  have p := Walk.exit (H++[keyData (entries xs),J]) [] r (paddedWalk xs l k a v [false] t (tally xs.length) r) v
  unfold rowState at p
  rw [keysAreOwners] at p
  have u := clearAt H (ownerBits xs) (J::[]::r) h
  have w := clearAt (H++[[]]) J ([]::r) (Nat.le_trans (binSize _) v)
  exact p.next (u.next w)
#print axioms paddedOk
end SatReview.Gen.Hist.VM.Forge
