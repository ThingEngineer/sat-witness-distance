import ForgeSuccessor
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def advanceCode (i : Nat) : Listing :=
  [.take (i+4) 2 2 1, .put 1 false 0, .put (i+4) true 3,
    .take 1 5 4 4, .put (i+4) false 3]
def increment (i : Nat) : Block := ⟨advanceCode i,_,lin 4 3⟩
def atCarry (k : Nat) (w : Bank) (b : Bits) (r : Bank) :=
  []::tally k::[]::[]::(w++(b::r))

theorem lower (k : Nat) (a : Bits) : ticks k (false::a) = false::ticks k a := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg (List.cons false) h

theorem resetLow (k : Nat) (w : Bank) (b : Bits) (r : Bank) :
    Route (advanceCode w.length) ⟨3,atCarry k w b r⟩ (2*k+1)
      ⟨5,arena (w++(ticks k b::r))⟩ := by
  let P := advanceCode w.length
  have p : At P 3 (.take 1 5 4 4) := rfl
  induction k generalizing b with
  | zero => exact Route.one (Step.take [[]] [] ([]::[]::(w++(b::r))) p)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*k),Nat.add_assoc]
    have u := Step.take [[]] (tally (k+1)) ([]::[]::(w++(b::r))) p
    have v := Step.put ([]::tally k::[]::[]::w) b r
      (show At P 4 (.put (w.length+4) false 3) from rfl)
    have g := ih (false::b)
    rw [lower] at g
    exact ((Route.one u).join (Route.one v)).join g
#print axioms lower
#print axioms resetLow
end SatReview.Gen.Hist.VM.Forge
