import CascadePlan
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def short (xs : Signals) (n : Nat) :=
  xs.length ≤ n ∧ Small xs (2*n)
theorem fixed (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (p : i ≤ g.length)
    (e : (edge b xs i g).length ≤ n) : short (Duplex.side b xs i).value n := by
  let u := (xs.take b.width).take b.width
  let w := Columns.first b
  let a := Columns.out b i
  have t : Duplex.gates b xs i = ((Columns.log w i).gates ++
      ((Matrix.logs u a.value b.rows.enum a.next).gates ++ [])) ++ [] := rfl
  rw [edge,t,Tile.emptyRight,Tile.emptyRight,tapeJoin] at e
  have k := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _)) e
  have h := Nat.le_trans (Columns.fresh w i g p) k
  rw [(Columns.count w i).left] at h
  have l := Nat.le_trans (Nat.le_add_left _ _) h
  exact ⟨Nat.le_trans (Nat.le_of_eq (Columns.count w i).right) l,
    Columns.small w (Nat.mul_le_mul_left 2 h)⟩
theorem rowShort (x : Aux) (ys : Signals) (i n : Nat)
    (l : (Tensor.arm x ys i).next ≤ n) : Small (Tensor.arm x ys i).value (2*n) := by
  induction ys generalizing i with
  | nil => intro z h; cases h
  | cons y ys ih =>
    have u : (Tensor.arm x ys (i+4)).next ≤ n := l
    have t := u
    rw [Tensor.armSize] at t
    intro z h
    have v : z ∈ aux (i+3)::(Tensor.arm x ys (i+4)).value := h
    cases v with
    | head => exact Nat.le_trans (binSize (2*(i+3))) (Nat.mul_le_mul_left 2
        (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) t)))
    | tail _ h => exact ih (i+4) u _ h
theorem patchKeys (xs ys : Signals) (i n : Nat)
    (l : (Tensor.patch xs ys i).next ≤ n) : Small (Tensor.patch xs ys i).value (2*n) := by
  induction xs generalizing i with
  | nil => intro z h; cases h
  | cons x xs ih =>
    let j := (Tensor.arm x ys i).next
    have k : (Tensor.patch xs ys j).next ≤ n := l
    have u := k
    rw [Tensor.patchSize] at u
    have a := rowShort x ys i n (Nat.le_trans (Nat.le_add_right _ _) u)
    have m {v w : Signals} (p : Small v (2*n)) (q : Small w (2*n)) : Small (v++w) (2*n) := by
      induction v with
      | nil => exact q
      | cons x v h =>
        rw [List.cons_append]
        intro t e
        cases e with
        | head => exact p x (.head _)
        | tail _ e => exact h (fun y f => p y (.tail _ f)) _ e
    exact m a (ih j k)
#print axioms fixed
#print axioms rowShort
#print axioms patchKeys
end SatReview.Gen.Hist.VM.Cascade
