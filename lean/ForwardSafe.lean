import ForwardMachine
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem append {xs ys : Gates} (a : legal xs) (b : legal ys) : legal (xs++ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    intro y h
    rw [List.cons_append] at h
    cases h with
    | head => exact a _ (.head _)
    | tail _ t => exact ih (fun z hz => a z (.tail _ hz)) _ t
theorem singleOk {x : Gate} (h : allowed x) : legal [x] := by
  intro y e
  cases e with
  | head => exact h
  | tail _ t => cases t
variable {α β : Type} {k l : Nat}
def safe {p : Build α k} (h : Logged p) := ∀ i, legal (h i).gates
theorem unit (x : α) : safe (unitLog x) := by intro i y h; cases h
theorem seq {p : Build α k} {q : α → Build β l}
    {u : Logged p} {v : ∀ x, Logged (q x)}
    (a : safe u) (b : ∀ x, safe (v x)) : safe (seqLog u v) :=
  fun i => append (a i) (b (p i).value (p i).next)
theorem eachSafe {p : α → Build β 0} {u : ∀ a, Logged (p a)}
    (h : ∀ a, safe (u a)) (xs : List α) : safe (eachLog u xs) := by
  induction xs with
  | nil => exact Forward.unit _
  | cons x xs ih =>
    rw [eachLog]
    apply Forward.seq (h x)
    intro _
    apply Forward.seq ih
    exact fun _ => Forward.unit _
theorem forSafe {p : α → Build Unit 0} {u : ∀ a, Logged (p a)}
    (h : ∀ a, safe (u a)) (xs : List α) : safe (forLog (xs:=xs) u) := by
  unfold forLog
  apply Forward.seq (eachSafe h xs)
  exact fun _ => Forward.unit _
#print axioms append
#print axioms singleOk
#print axioms unit
#print axioms seq
#print axioms eachSafe
#print axioms forSafe
end SatReview.Gen.Hist.VM.Forward
