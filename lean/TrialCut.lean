import TrialCombine
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem splitLast (xs : Bus) (n : Nat) (hn : xs.length = n+1) :
    ∃ x, xs.reverse = x :: (xs.take n).reverse := by
  have aux (l : Bus) (k : Nat) (h : l.length = k+1) :
      ∃ x, ∀ t : Bus, List.reverseAux l t = x :: List.reverseAux (l.take k) t := by
    induction k generalizing l with
    | zero =>
      cases l with
      | nil => cases h
      | cons v l =>
        cases l with
        | nil => exact ⟨v,fun _ => rfl⟩
        | cons _ _ => cases h
    | succ k ih =>
      cases l with
      | nil => cases h
      | cons v l =>
        cases ih l (Nat.succ.inj h) with
        | intro x hx => exact ⟨x,fun t => hx (v::t)⟩
  cases aux xs n hn with
  | intro x hx => exact ⟨x,hx []⟩

theorem cutReady {d n : Nat} {xs : Bus} (h : Ready d xs) (l : xs.length = n+1) :
    Ready d (xs.take n) := by
  cases splitLast xs n l with
  | intro x hx =>
    have t := readyRev h
    rw [hx] at t
    have b := readyRev (restReady t)
    rw [Job.sameBus] at b
    exact b
#print axioms splitLast
#print axioms cutReady
end SatReview.Gen.Hist.VM.Trial
