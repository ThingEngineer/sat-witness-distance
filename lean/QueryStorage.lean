import QueryMapBound
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {q : Chance} {base : Input} {v : HistoryState} {D : Nat}
theorem limitBound (a : VotingScale q base D) (h : shrinking q base v) : v.snd ≤ 2^D :=
  Nat.le_trans (sumDrop (Nat.lt_of_lt_of_le (scalePos q) (Nat.le_add_right _ _)) h).left
    (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) (Nat.le_trans (Nat.le_add_right _ 2) a.word))

def stored (D : Nat) (v : HistoryState) := ∀ m, m ∈ v.fst → smallMap D m

theorem quotientSmall (a r : Nat) : a / 2^r ≤ a := by
  have u := Nat.mul_le_mul_right (a / 2^r) (show 1 ≤ 2^r from powPos _)
  rw [Nat.one_mul] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.le_add_left _ (a % 2^r)) (Nat.le_of_eq (qrDecomp _ _)))

theorem storedNext (a : VotingScale q base D) (h : shrinking q base v)
    (u : stored D v) (m : Program) (b : Bits) :
    stored D (chooseNext q m base v b) := by
  unfold chooseNext
  cases Nat.lt_or_ge v.snd (threshold base) with
  | inl l => rw [if_neg (Nat.not_le_of_gt l)]; exact u
  | inr l =>
    rw [if_pos l]
    intro k z
    cases z with
    | tail _ p => exact u k p
    | head =>
      have t := Nat.le_trans (quotientSmall v.snd base.r) (limitBound a h)
      exact storeBound t a.period _

def storage (D : Nat) := numCap D + ((mapCap D+1)*D+1)
theorem historyBound (a : VotingScale q base D) (h : shrinking q base v) (u : stored D v) :
    (historyBits v).length ≤ storage D := by
  have l := Nat.le_trans (Nat.le_of_lt (mapsFit h)) a.stages
  have e := listMaximum putMap (mapCap D) v.fst [] u
  have k := Nat.le_trans e (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
  exact Nat.le_trans (putBound (limitBound a h) _) (Nat.add_le_add_left k _)

open Iso.Budget
def storageFee {F : Nat → Nat} (a : Budget F) : Budget (fun s => storage (F s)) :=
  let u := ((fixed 2).mul (a.add (fixed 1))).add (fixed 1)
  let f := fun {G : Nat → Nat} (g : Budget G) => ((g.add (fixed 1)).mul a).add (fixed 1)
  u.add (f (u.add (f u)))

theorem storagePaid (a : VotingScale q base D) (h : shrinking q base v) (u : stored D v) :
    (historyBits v).length ≤ (storageFee Budget.size).clock.bound D :=
  Nat.le_trans (historyBound a h u) ((storageFee Budget.size).covers D)
#print axioms limitBound
#print axioms quotientSmall
#print axioms storedNext
#print axioms historyBound
#print axioms storagePaid
end SatReview.Gen.Hist.VM.Query
