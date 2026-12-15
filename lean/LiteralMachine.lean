import LiteralRoute
namespace SatReview.Gen.Hist.VM
open Names
theorem literalRun (w x y : Bits) (v : Bool) (c : Bits) (R : Bool → Bits → Prop)
    (k : Nat) (hk : 6 ≤ k)
    (cont : ∀ h t, t.length ≤ x.length → Judges (scanState 39 w t y (v || h) c) (allowance t k) (R h t)) :
    Judges (scanState 28 w x y v c) (allowance x k) (litTest w x R) := by
  induction w generalizing x y k with
  | nil =>
    cases x with
    | nil => exact reject (take1 pc28 [] [] [y,flag v,c]) (localCost _ (Nat.le_trans (by decide) hk)) noIndex
    | cons b t =>
      have l := take1 pc28 [] (b::t) [y,flag v,c]
      cases b with
      | false => exact reject (l.join (take0 pc29 [] [t,y,flag v,c])) (localCost _ (Nat.le_trans (by decide) hk)) noIndex
      | true => exact reject (l.join (take0 pc34 [] [t,y,flag v,c])) (localCost _ (Nat.le_trans (by decide) hk)) noIndex
  | cons a w ih =>
    cases x with
    | nil => exact reject (take1 pc28 (a::w) [] [y,flag v,c]) (localCost _ (Nat.le_trans (by decide) hk)) noLiteral
    | cons b t =>
      cases b with
      | true =>
        have j := ih t (a::y) (2+k) (Nat.le_trans hk (Nat.le_add_left _ _))
          (fun h u l => (cont h u (Nat.le_trans l (Nat.le_succ _))).before (restoreIndex a w u y _ c) (spendTail u k 2))
        exact (j.before (shiftIndex a w t y v c) (spend t true k (by decide))).iff nextIndex.symm
      | false =>
        cases t with
        | nil =>
          have bad : litTest (a::w) [false] R → False := by
            intro h
            cases atIndex.mp h with
            | intro b u =>
              cases u with
              | intro t z => cases z.left
          have l := (take1 pc28 (a::w) [false] [y,flag v,c]).join (take0 pc29 (a::w) [[],y,flag v,c])
          cases a with
          | false =>
            exact reject ((l.join (put0 pc30 w _)).join (take1 pc32 (false::w) [] _))
              (localCost _ (Nat.le_trans (by decide) hk)) bad
          | true =>
            exact reject ((l.join (put0 pc31 w _)).join (take1 pc33 (true::w) [] _))
              (localCost _ (Nat.le_trans (by decide) hk)) bad
        | cons d u =>
          have j := (cont (a == d) u (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))).before (readSign a d w u y v c)
            (spendFront u d k (by decide))
          exact (j.before (Route.stay _) (spendFront (d::u) false k (by decide))).iff signTest.symm
#print axioms literalRun
end SatReview.Gen.Hist.VM
