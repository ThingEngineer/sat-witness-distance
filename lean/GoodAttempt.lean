import FreshRecovery
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {q : Chance} {m : Program} {g : CNF n}
def succeeds (p d : Nat) (r : Attempt n) :=
  p*tapes r.cost ≤ d*wins r.cost r.run

theorem jointFraction {a t i w : Nat} (h : a ≤ 8*i) (l : i*(15*t) ≤ 16*w) :
    15*(a*t) ≤ 128*w := by
  have u := Nat.mul_le_mul_right (15*t) h
  rw [rotateProduct a 15,Rank.reassoc 8] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_left 8 l)
  rw [← Rank.reassoc 8] at v
  exact v

theorem trialRate (ok : trusted q m) (w : Width g) {j : Nat}
    (h : tapes (hashBits n j) ≤ 8*coinTotal (hashBits n j)
      (fun a => bit (isolated n j (indicator g) a))) :
    succeeds 15 128 (trial q m g j) := by
  have l := coinMono (hashBits n j) _ _ (fun a _ => conditionalWins ok w j a)
  rw [coinRight,coinScale] at l
  unfold succeeds
  rw [trialWins]
  have v : (trial q m g j).cost = hashBits n j + freshBits q m g j := rfl
  rw [v,tapeMul]
  exact jointFraction h l

theorem goodTrial (ok : trusted q m) (w : Width g) (s : Has g) :
    ∃ j, 0 < j ∧ j ≤ n+1 ∧ succeeds 15 128 (trial q m g j) := by
  cases sourceLevel s with
  | intro j u => exact ⟨j,u.left,u.right.left,trialRate ok w u.right.right⟩

def misses (r : Attempt n) := failures r.cost (fun b => (r.run b).isSome)

theorem outcome (r : Attempt n) : wins r.cost r.run + misses r = tapes r.cost :=
  totalTapes _ _

theorem missBound (r : Attempt n) : misses r ≤ tapes r.cost :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (outcome r))

theorem failRate {r : Attempt n} (h : succeeds 15 128 r) :
    128*misses r ≤ 113*tapes r.cost := by
  have a := congrArg (fun x => 128*x) (outcome r)
  dsimp only at a
  rw [Nat.mul_add] at a
  have b : 128*tapes r.cost = 15*tapes r.cost+113*tapes r.cost := Rank.addProduct 15 113 _
  exact plusCancel (Nat.le_trans (Nat.add_le_add_right h _) (Nat.le_of_eq (a.trans b)))
#print axioms jointFraction
#print axioms trialRate
#print axioms goodTrial
#print axioms outcome
#print axioms missBound
#print axioms failRate
end SatReview.Gen.Hist.Iso
