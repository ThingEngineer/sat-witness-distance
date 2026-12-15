import TapeSums
namespace SatReview.Gen.Hist
open Names
variable {t k : Nat} {E : Bits → Prop}

theorem tallyBits (f : Bits → Bool) (n : Nat) :
    Tally n (fun b => f b = true) (coinTotal n (fun b => bit (f b))) := by
  induction n generalizing f with
  | zero =>
    rw [Tally,coinTotal]
    cases f [] with
    | false => exact Or.inr ⟨(fun h => by cases h),rfl⟩
    | true => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Tally]
    exact ⟨_,_,ih (fun b => f (false::b)),ih (fun b => f (true::b)),rfl⟩

theorem disjointCoins (h : Tally t E k) (f : Bits → Bool)
    (v : ∀ b : Bits, b.length = t → E b → f b = false) :
    k + coinTotal t (fun b => bit (f b)) ≤ tapes t := by
  induction t generalizing E k f with
  | zero =>
    rw [Tally] at h
    rw [coinTotal]
    cases h with
    | inl r => rw [r.right,v [] rfl r.left]; exact Nat.le_refl _
    | inr r =>
      rw [r.right]
      cases f [] <;> decide
  | succ t ih =>
    rw [Tally] at h
    cases h with
    | intro x hx =>
      cases hx with
      | intro y u =>
        have a := ih u.left (fun b => f (false::b)) (fun b l => v _ (congrArg Nat.succ l))
        have b := ih u.right.left (fun b => f (true::b)) (fun b l => v _ (congrArg Nat.succ l))
        rw [u.right.right,coinTotal,tapes,Nat.add_assoc,Nat.add_left_comm y,← Nat.add_assoc]
        exact Nat.add_le_add a b

def markScale (p : Chance) := 4*p.den
def markMean (p : Chance) := 4*(p.den-p.num)

theorem rateCap (p : Chance) (f : Bits → Bool) (h : AtLeast p.num p.den t E)
    (v : ∀ b : Bits, b.length = t → E b → f b = false) :
    markScale p * coinTotal t (fun b => bit (f b)) ≤ markMean p * tapes t := by
  cases h with
  | intro k z =>
    have l := Nat.mul_le_mul_left p.den (disjointCoins z.left f v)
    rw [Nat.mul_add] at l
    have e := Nat.le_trans (Nat.add_le_add_right z.right _) l
    have q : p.den*tapes t = p.num*tapes t + (p.den-p.num)*tapes t := by
      rw [← Rank.addProduct,widthSplit (Nat.le_of_lt p.belowOne)]
    rw [q] at e
    unfold markScale markMean
    rw [Rank.reassoc,Rank.reassoc]
    exact Nat.mul_le_mul_left 4 (plusCancel e)

theorem rateSpace (p : Chance) : markMean p+1+1 ≤ p.den+p.den := by
  let r := p.den-p.num
  have a : p.num+r = p.den := widthSplit (Nat.le_of_lt p.belowOne)
  have h := p.advantage
  rw [← a] at h
  have z : r+1 ≤ p.num := plusCancel (a := p.num) h
  have t := Nat.add_le_add_right z r
  rw [Nat.succ_add,a] at t
  have e := Nat.add_le_add t t
  rw [Nat.succ_add,Nat.add_succ] at e
  have w : 4*r = (r+r)+(r+r) := by
    rw [← twiceN,← twiceN,← Rank.reassoc]
  unfold markMean
  rw [w]
  exact e
#print axioms tallyBits
#print axioms disjointCoins
#print axioms rateCap
#print axioms rateSpace
end SatReview.Gen.Hist
