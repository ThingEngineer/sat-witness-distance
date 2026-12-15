import KnowledgeConvert
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def knows (a : Env) (es : Table) (xs : Signals) := ∀ x, x ∈ xs → Known a es x.id
theorem Ext.all (p : Ext a c es fs) {xs : Signals} (h : knows a es xs) : knows a fs xs :=
  fun x hx => p.keep _ (h x hx)
theorem signals (e : Nat) (u : Span a c c (c+k) es fs) :
    knows a fs (Signal.signals e c k) := by
  have l (n : Nat) (le : n ≤ k) : knows a fs (Signal.signals e c n) := by
    induction n with
    | zero => intro x hx; cases hx
    | succ n ih =>
      rw [Signal.outputStep]
      intro x hx
      cases hx with
      | head => exact u.covers (c+n) (Nat.le_add_right _ _) (Nat.add_lt_add_left le _)
      | tail _ t => exact ih (Nat.le_of_succ_le le) _ t
  exact l k (Nat.le_refl _)
theorem bus (d : Input) (p : Span a (cutoff d) (cutoff d) (cutoff d+(d.r-1)) es fs) :
    knows a fs (addressBus d) := by
  intro x hx
  exact signals d.extra p x ((reverseLists x (converted d).value).mp hx)
theorem sameBits (d : Input) (o : LayoutOK d) (t : Nat) :
    convertedBits (scoreEnv d t) (d.r-1) = Circuit.tail (d.r-1) t := by
  apply Direct.serialEq
  intro j hj
  have h : j+1 < d.r := by
    have z := Nat.succ_lt_succ hj
    have l : d.r-1+1 = d.r := (Nat.add_comm _ _).trans (widthSplit o.pos)
    exact Nat.lt_of_lt_of_le z (Nat.le_of_eq l)
  exact (evalValid o.axis t).left _ (Nat.lt_of_lt_of_le h (Nat.le_trans o.fits (cutBound d)))
#print axioms Ext.all
#print axioms signals
#print axioms bus
#print axioms sameBits
end SatReview.Gen.Hist.VM.Knowledge
