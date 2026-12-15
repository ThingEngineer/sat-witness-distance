import EmitMachine
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
-- Charge an iteration at its own width instead of the maximum width.
def Span (i : Nat) (p : Forge.Block) (k : Nat) (x y : Bank) :=
  Route (repeatCode i p.code) ⟨0,arena x⟩ k ⟨0,arena y⟩

variable {i d k l c : Nat} {p : Forge.Block} {x y z : Bank}
theorem Span.idle (i : Nat) (p : Forge.Block) (x : Bank) : Span i p 0 x x := Route.stay _

theorem Span.more (u : Span i p k x y) (e : k ≤ l) : Span i p l x y := Route.weaken u e

theorem Span.plus (a : Span i p k x y) (b : Span i p l y z) : Span i p (k+l) x z :=
  Route.join a b

theorem Span.close (w : Bank) (a : Bits) (r : Bank)
    (f : Span w.length p k x (w++((false::a)::r))) :
    Runs (each w.length p).code (arena x) (k+1) (arena (w++(a::r))) :=
  Route.join f (Forge.done 0 p w a r)

theorem priced (h : Forge.Walk d i p 1 x y) (e : Forge.price p = ⟨c,1⟩) :
    Span i p ((c+2)*(d+1)) x y := by
  have u : p.bill d ≤ c*(d+1) := by
    have a := p.paid.covers d
    unfold Forge.price at e
    rw [e] at a
    have b : (Clock.mk c 1).bound d = c*(d+1) := by
      show c * (1*(d+1)) = _
      rw [Nat.one_mul]
    exact Nat.le_trans a (Nat.le_of_eq b)
  have t : 1+p.bill d+1 ≤ (c+2)*(d+1) := by
    rw [Nat.add_comm 1,Nat.add_assoc,Rank.addProduct]
    exact Nat.add_le_add u (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm)
      (Nat.mul_le_mul_left 2 (Nat.succ_pos d)))
  exact Route.weaken h (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) t)
#print axioms Span.idle
#print axioms Span.more
#print axioms Span.plus
#print axioms Span.close
#print axioms priced
end SatReview.Gen.Hist.VM.Emit
