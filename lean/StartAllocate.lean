import StartLabel
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem mirror (xs ys zs : Bus) :
    List.reverseAux (List.reverseAux xs ys) zs =
      List.reverseAux ys (xs++zs) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x _ ih => exact ih (x::ys)

theorem keptRank (e : Nat) : backwards e = ownerBits (rankBus e).reverse :=
  congrArg ownerBits (mirror (allocBits e).value [] [R]).symm

theorem named {d e : Nat} (h : ceiling e ≤ d) (g b u : Bits) (r : Bank)
    (j : Nat) (l : j ≤ e) (s : Bits) :
    Forge.Walk d 11 nameOne j (building 0 g b (markers j s) u r) (building j g b s u r) := by
  induction j generalizing s with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    have t := Nat.le_trans (kMono (Nat.succ_le_succ l)) (earlier (earlier (baseRoom h)))
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::s)).append (nameStep t g b s u r)

theorem countMarks (e : Nat) (s : Bits) : unary e s = markers e (false::s) := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (List.cons true) ih

def allocateCode := bootCode ;; each 11 nameOne

theorem allocateOk {d e v : Nat} (h : ceiling e ≤ d) (l : (Forge.binary v).length ≤ d)
    (g s u : Bits) (r : Bank) :
    Good d allocateCode (beginAt g (unary (e+1) s) (putNumber v u) r)
      (building e g (Forge.binary v) s (putNumber v u) r) := by
  let b := Forge.binary v
  let z := putNumber v u
  have a := bootOk l e g s u r
  rw [countMarks e s] at a
  have m := named h g b z r e (Nat.le_refl _) (false::s)
  exact a.next (Forge.Walk.exit (nameHead e g b) s
    (z::markers e [false]::backwards e::r) m (extraRoom h))
#print axioms mirror
#print axioms keptRank
#print axioms named
#print axioms countMarks
#print axioms allocateOk
end SatReview.Gen.Hist.VM.Start
