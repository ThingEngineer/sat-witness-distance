import AxisMatch
namespace SatReview.Gen.Hist
open Names
variable {k i : Nat} {d : Input} {a : Env}
theorem revSignal (x : Aux) (xs : Signals) :
    (x::xs).reverse = xs.reverse ++ [x] := by
  have e (ys zs : Signals) :
      List.reverseAux ys (zs ++ [x]) = List.reverseAux ys zs ++ [x] := by
    induction ys generalizing zs with
    | nil => rfl
    | cons y _ ih => exact ih (y::zs)
  exact e xs []

theorem conversionIndex (rank : Bus) (k i : Nat) :
    let c := conversions rank k i
    c.next = i+k ∧ ∀ j, j < k → c.value.reverse.getD j root = aux (i+j) := by
  induction k with
  | zero => exact ⟨rfl,fun j h => False.elim (Nat.not_lt_zero j h)⟩
  | succ k ih =>
    let p := conversions rank k i
    have ne : p.next = i+k := ih.left
    have eq : (conversions rank (k+1) i).value = aux p.next :: p.value := rfl
    dsimp only
    refine ⟨congrArg Nat.succ ne,?_⟩
    intro j lt
    rw [eq,revSignal]
    have len : p.value.reverse.length = k := conversionLength rank k i
    cases Nat.lt_or_ge j k with
    | inl l => rw [atLeft _ _ _ (Nat.lt_of_lt_of_eq l len.symm)]; exact ih.right _ l
    | inr g =>
      have t := atRight p.value.reverse [aux p.next] 0
      rw [len] at t
      rw [Nat.le_antisymm (Nat.le_of_lt_succ lt) g]
      exact t.trans (congrArg aux ne)

theorem convBit (d : Input) (a : Env) (k : Nat) (le : k ≤ d.extra)
    (h : valid a (conversions (rankBus d.extra) k (cutoff d)).rows) :
    ∀ j, j < k → a (cutoff d+j) = !xor2 (a 0) (a (j+1)) := by
  induction k with
  | zero => exact fun j l => False.elim (Nat.not_lt_zero j l)
  | succ k ih =>
    let p := conversions (rankBus d.extra) k
    let w := (rankBus d.extra).getD (k+1) R
    let f := fun acc : Signals => seqB (convert w) fun x => done (x :: acc)
    let n := (p (cutoff d)).next
    have t := (validSeq a p f (cutoff d)).mp h
    have e : a n = !xor2 (av a root) (readW a w) :=
      (convertValue a w n).mp ((validSeq a (convert w) (fun x => done (x :: (p (cutoff d)).value)) n).mp t.right).left
    have en : n = cutoff d+k := (conversionIndex _ _ _).left
    have ew : readW a w = a (k+1) := rankRead a d.extra _ (Nat.succ_le_succ le)
    rw [en,ew,root,auxRead] at e
    intro j lt
    cases Nat.lt_or_ge j k with
    | inl l => exact ih (Nat.le_of_succ_le le) t.left j l
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ lt) g]; exact e

#print axioms revSignal
#print axioms conversionIndex
#print axioms convBit
end SatReview.Gen.Hist
