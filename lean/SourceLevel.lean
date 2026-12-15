import HitLevel
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat}
def indicator (g : CNF n) (x : Nat) := bit (eval (asBit x) g)
def surviving (g : CNF n) (j : Nat) (b : Bits) (a : Assignment) :=
  Accept g a ∧ passes n j b a = true

def indexOf : Nat → Assignment → Nat
  | 0,_ => 0
  | k+1,a => readRank a k

theorem indexBound (n : Nat) (a : Assignment) : indexOf n a < 2^n := by
  cases n with
  | zero => exact Nat.zero_lt_succ _
  | succ k => exact rankBound a k

theorem indexBits (n : Nat) (a : Assignment) : agree n a (asBit (indexOf n a)) := by
  cases n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k => exact rankDigits a k

theorem sourceLevel {g : CNF n} (h : Has g) :
    ∃ j, 0 < j ∧ j ≤ n+1 ∧ tapes (hashBits n j) ≤
      8*coinTotal (hashBits n j) (fun b => bit (isolated n j (indicator g) b)) := by
  have a : bounded n (indicator g) := by
    intro x _
    unfold indicator
    cases eval (asBit x) g <;> decide
  cases h with
  | intro w hw =>
    let x := indexOf n (extend n w)
    have e : eval (asBit x) g = true := onlyDeclared g _ _ (indexBits n _) hw
    have v : indicator g x = 1 := by rw [indicator,e]; rfl
    apply someLevel a
    have u := termUnder (indexBound n (extend n w)) (indicator g)
    exact Nat.le_trans (Nat.le_of_eq v.symm) u

theorem survivesAt {g : CNF n} {j : Nat} {b : Bits} {a : Assignment}
    (h : surviving g j b a) : 0 < live n j (indicator g) (indexOf n a) b := by
  have v := indexBits n a
  have e : eval (asBit (indexOf n a)) g = true := onlyDeclared g _ _ v h.left
  rw [live,indicator,passBit,e,← passLocal v,h.right]
  exact Nat.zero_lt_succ _

theorem uniqueSource {g : CNF n} {j : Nat} {b : Bits} (h : isolated n j (indicator g) b = true) :
    ∃ a, surviving g j b a ∧ ∀ c, surviving g j b c → agree n a c := by
  have one (k : Nat) (p : (k == 1) = true) : k = 1 := by
    cases k with
    | zero => cases p
    | succ k => cases k with
      | zero => rfl
      | succ k => cases p
  have e : kept n j (indicator g) b = 1 := one _ h
  have p : 0 < kept n j (indicator g) b := Nat.le_of_eq e.symm
  cases findPositive (f:=fun x => live n j (indicator g) x b) p with
  | intro x u =>
    refine ⟨asBit x,?_,?_⟩
    · have l := u.right
      unfold live indicator passBit at l
      unfold surviving Accept
      have good (v w : Bool) (t : 0 < bit v * bit w) : v = true ∧ w = true := by
        cases v <;> cases w <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (Nat.not_lt_zero _ t)
      exact good _ _ l
    · intro c hc
      have z := uniquePositive (f:=fun x => live n j (indicator g) x b) e u.left
        (indexBound n c) u.right (survivesAt hc)
      rw [z]
      exact fun i hi => (indexBits n c i hi).symm
#print axioms indexBound
#print axioms indexBits
#print axioms sourceLevel
#print axioms survivesAt
#print axioms uniqueSource
end SatReview.Gen.Hist.Iso
