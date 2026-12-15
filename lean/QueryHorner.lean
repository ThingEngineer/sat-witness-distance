import QueryBinary
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable (h k b y : Bits) (r : Bank)
theorem digitStep (v : Bool) (t : Bits) (i D : Nat) (l : i ≤ D) :
    Route expandCode ⟨4,buf (true::v::t) h k b i y r⟩ (digitTime D)
      ⟨4,buf t h k b (bit v+2*i) y r⟩ := by
  have d := ((doubleRun ⟨v::t,h,k,b⟩ y r i).grow (twiceMono l)).atPC doubleHere
  have z := take0 (show At expandCode 4 (.take 0 12 12 5) from rfl)
    (true::v::t) (h::k::b::tally i::[]::[]::y::r)
  have u := (z.join d).join (take0 (show At expandCode 10 (.take 0 4 4 11)
    from rfl) (v::t) _)
  cases v with
  | false =>
    rw [show bit false = 0 from rfl,Nat.zero_add]
    exact u.weaken (Nat.le_succ _)
  | true =>
    rw [Nat.add_comm (bit true)]
    exact u.join (push4 (show At expandCode 11 (.put 4 false 4) from rfl) _ _ _ _ _ _)

theorem foldDigits (ds t : Bits) (D : Nat) (l : Selector.val ds ≤ D) :
    Route expandCode ⟨4,buf (high ds t) h k b 0 y r⟩ (digitTime D * ds.length)
      ⟨4,buf t h k b (Selector.val ds) y r⟩ := by
  induction ds generalizing t with
  | nil => exact Route.stay _
  | cons v ds ih =>
    have a := Nat.mul_le_mul_right (Selector.val ds) (show 1 ≤ 2 by decide)
    rw [Nat.one_mul] at a
    have e := Nat.le_trans a (Nat.le_trans (Nat.le_add_left _ (bit v)) l)
    rw [List.length_cons,Nat.mul_succ]
    exact (ih _ e).join (digitStep _ _ _ _ _ _ _ _ _ e)
#print axioms digitStep
#print axioms foldDigits
end SatReview.Gen.Hist.VM.Query
