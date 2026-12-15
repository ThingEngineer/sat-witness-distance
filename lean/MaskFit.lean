import MaskAll
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem numberSize (ys : List Nat) (u : Nat) :
    (Forge.binary (ys.getD u 0)).length ≤ (table ys).length := by
  induction ys generalizing u with
  | nil =>
    cases u <;> exact Nat.zero_le _
  | cons x xs ih =>
    have k : (table (x::xs)).length = (putNumber x (table xs)).length+1 := rfl
    rw [k]
    apply Nat.le_trans _ (Nat.le_succ _)
    cases u with
    | zero => exact encodedRoom x (table xs)
    | succ u => exact Nat.le_trans (ih u) (numberMonotone _ _)

theorem canRead {d n : Nat} (ys : List Nat) (f : Nat → Nat)
    (len : ys.length ≤ n) (sizeEq : (table ys).length ≤ d)
    (ok : ∀ u, u < n → ys.getD u 0 = f u) : supplies d ys f 0 n := by
  refine ⟨len,?_⟩
  intro u l
  rw [Nat.zero_add]
  exact ⟨ok u l,Nat.le_trans (numberSize ys u) sizeEq⟩

theorem readyNames {d j i : Nat} (h : Canopy.Space d j i)
    (b : 2^j+1 ≤ d) (ys : List Nat) (f : Nat → Nat)
    (len : ys.length ≤ 2^j) (sizeEq : (table ys).length ≤ d)
    (ok : ∀ u, u < 2^j → ys.getD u 0 = f u) :
    Safe ⟨j,(names j i).value,ys,f⟩ d := by
  have l : (names j i).value.length = 2^j := (leafNames j i).len
  have p := Canopy.leafSigns (i:=i) (d:=d) (List.range (2^j))
    (by rw [rangeSize]; exact h.leaves)
  have s := canRead ys f len sizeEq ok
  rw [← l] at s b
  exact ⟨p.left,p.right,s,l,b,h.height,h.save,sizeEq⟩
#print axioms numberSize
#print axioms canRead
#print axioms readyNames
end SatReview.Gen.Hist.VM.Mask
