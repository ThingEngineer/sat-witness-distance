import ForgeEnumerate
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Input is one key per physical position, in position order.
-- No position indices, signs of cycle literals, or buckets are inputs.
def ownerBits : Bus → Bits
  | [] => [false]
  | x::xs => token (binary (key x)) (ownerBits xs)
theorem keysZip {n : Nat} (xs : Bus) (ys : Group n) (l : xs.length = ys.length) :
    keyData (xs.zip ys) = ownerBits xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases l
    | cons y ys => exact congrArg (token (binary (key x))) (ih ys (Nat.succ.inj l))

theorem keysAreOwners (xs : Bus) : keyData (entries xs) = ownerBits xs :=
  keysZip xs _ (indicesLength _ (Nat.le_refl _) []).symm

def bucketCode := each 13 keyPass ;; wipe 11 ;; wipe 12
def ownership (xs : Bus) (r : Bank) := ownerBits xs::[]::markers (Gen.room xs) [false]::r

theorem bucketsOk {d : Nat} (xs : Bus) (l : xs.length ≤ d) (v : Gen.room xs ≤ d)
    (h : (ownerBits xs).length ≤ d) (t : Bits) (r : Bank) :
    Good d bucketCode (unsorted xs.length t (ownership xs r))
      (unsorted xs.length (back (allCycles xs) t) ([]::[]::[]::r)) := by
  let s := back (allCycles xs) t
  let H : Bank := [[],[],[],[],[],[],[],[],[],s,tally xs.length]
  let J := binary (Gen.room xs)
  have p := Walk.exit (H++[keyData (entries xs),J]) [] r (ringsWalk xs l v t (tally xs.length) r) v
  unfold rowState at p
  rw [keysAreOwners] at p
  have u := clearAt H (ownerBits xs) (J::[]::r) h
  have w := clearAt (H++[[]]) J ([]::r) (Nat.le_trans (binSize _) v)
  exact p.next (u.next w)
#print axioms keysZip
#print axioms keysAreOwners
#print axioms bucketsOk
end SatReview.Gen.Hist.VM.Forge
