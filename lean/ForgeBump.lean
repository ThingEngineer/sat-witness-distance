import ForgeCarry
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem carryRun (w : Bank) (b : Bits) (k : Nat) (r : Bank) :
    Route (advanceCode w.length) ⟨0,atCarry k w b r⟩ (4*b.length+2*k+3)
      ⟨5,arena (w++(ticks k (up b)::r))⟩ := by
  let P := advanceCode w.length
  have p : At P 0 (.take (w.length+4) 2 2 1) := rfl
  have q : At P 2 (.put (w.length+4) true 3) := rfl
  induction b generalizing k with
  | nil =>
    have u := Step.take ([]::tally k::[]::[]::w) [] r p
    have v := Step.put ([]::tally k::[]::[]::w) [] r q
    have e := ((Route.one u).join (Route.one v)).join (resetLow k w [true] r)
    rw [Nat.add_comm 2 (_+1)] at e
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact e
  | cons x b ih =>
    have u := Step.take ([]::tally k::[]::[]::w) (x::b) r p
    cases x with
    | false =>
      have v := Step.put ([]::tally k::[]::[]::w) b r q
      have e := ((Route.one u).join (Route.one v)).join (resetLow k w (true::b) r)
      rw [Nat.add_comm 2 (_+1)] at e
      exact e.weaken (Nat.add_le_add_right (Nat.le_add_left _ _) 3)
    | true =>
      have v := Step.put [[]] (tally k) ([]::[]::(w++(b::r)))
        (show At P 1 (.put 1 false 0) from rfl)
      have e := ((Route.one u).join (Route.one v)).join (ih (k+1))
      rw [Nat.mul_succ 2,← Nat.add_assoc (4*b.length),Nat.add_comm 2 (_+3),
        Nat.add_right_comm _ 2 3] at e
      rw [List.length_cons,Nat.mul_succ,Nat.add_right_comm _ 4,up,lower,Nat.add_right_comm _ 4 3]
      exact e
#print axioms carryRun
end SatReview.Gen.Hist.VM.Forge
