import RebuildArrange
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def positiveBus (xs : Bus) := ∀ x, x ∈ xs → x.pos = true
theorem prefixPositive {xs : Bus} (h : positiveBus xs) (n : Nat) : positiveBus (xs.take n) := by
  induction n generalizing xs with
  | zero => intro x hx; cases hx
  | succ n ih =>
    cases xs with
    | nil => intro x hx; cases hx
    | cons x xs =>
      intro y hy
      cases hy with
      | head => exact h x (.head _)
      | tail _ t => exact ih (xs:=xs) (fun v hv => h v (.tail _ hv)) y t

theorem joinPositive {xs ys : Bus} (h : positiveBus xs) (k : positiveBus ys) :
    positiveBus (xs++ys) := by
  induction xs with
  | nil => exact k
  | cons x xs ih =>
    intro y hy
    cases hy with
    | head => exact h x (.head _)
    | tail _ t => exact ih (fun v hv => h v (.tail _ hv)) y t

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem mixedInfo (h : Cross.Legal a g f L) :
    positiveBus (mixed a) ∧ (mixed a).length = a.n+1 := by
  have u := Divider.stable (Divider.capacityOk h.frame []) (a.n+1) (Nat.le_refl _)
  have w : a.n+1-a.j ≤ (divided a).value.fst.length :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq u.count.symm)
  have b := Cross.outputKeys a
  refine ⟨joinPositive b.right (prefixPositive (fun x hx => (u.quotient x hx).left) _),?_⟩
  rw [mixed,Splice.body,appendSize,b.left,takeSize _ _ w,widthSplit h.width]

theorem constantsBound (h : Cross.Legal a g f L) : a.e+2 ≤ (Cross.found a).next := by
  let d := divided a
  let s := selection a.j a.m.kept d.next
  have t : a.e+2 ≤ d.next := Nat.le_trans h.frame.allocated (divideGrows _ _ _ _ _)
  have p : 0 < d.next := Nat.lt_of_lt_of_le (Nat.succ_pos _) t
  have k : d.next ≤ s.next := (selectionLaw a.j d.next a.m.kept p).grows
  exact Nat.le_trans (Nat.le_trans t k) (Nat.le.intro (portsNext (consts a.e)
    d.value.snd s.value.fst s.value.snd s.next a.j).symm)
#print axioms prefixPositive
#print axioms joinPositive
#print axioms mixedInfo
#print axioms constantsBound
end SatReview.Gen.Hist.VM.Rebuild
