import ForgeAlign
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def price (p : Block) := p.paid.clock
def plusC (a b : Clock) : Clock := ⟨a.factor+b.factor,Nat.max a.power b.power⟩
def loopC (a : Clock) : Clock := ⟨a.factor+3,a.power+1⟩
theorem seqC (p q : Block) : price (p ;; q) = plusC (price p) (price q) := rfl
theorem mulC (i : Nat) (p : Block) : price (each i p) = loopC (price p) := by
  let u := p.paid.clock
  have e : Nat.max 0 u.power = u.power := if_pos (Nat.zero_le _)
  have v : ∀ k, Nat.max k 0 = k := by
    intro k
    cases k with
    | zero => rfl
    | succ k => exact if_neg (Nat.not_succ_le_zero k)
  have t : price (each i p) =
      ⟨(1+u.factor+1)*1+1,Nat.max (Nat.max (Nat.max 0 u.power) 0+1) 0⟩ := rfl
  rw [t,e,v,v,Nat.add_comm 1,Nat.mul_one]
  rfl
theorem choiceC (i : Nat) (B : Bool → Block) :
    price (fork i B) =
      plusC (plusC ⟨1,0⟩ (plusC (price (B false)) (price (B true)))) ⟨1,0⟩ := rfl
#print axioms seqC
#print axioms mulC
#print axioms choiceC
end SatReview.Gen.Hist.VM.Forge
