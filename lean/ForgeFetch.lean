import ForgeSpill
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def fetch (i j : Nat) : Block :=
  ⟨[Ins.take (i+4) 4 4 1,.take (i+4) 2 2 3,.put (j+4) false 0,.put (j+4) true 0],_,lin 3 1⟩
variable {i j d : Nat} {F : Bits → Bits → Bank}
theorem readLoop (h : PairAt i j F) (a b t : Bits) :
    Runs (fetch i j).code (arena (F (frame a t) b)) (3*a.length+1)
      (arena (F t (rev a b))) := by
  let P := (fetch i j).code
  have g := liftPair h [[],[],[],[]]
  induction a generalizing b with
  | nil => exact popPort (show At P 0 (.take (i+4) 4 4 1) from rfl) (g.left b) (false::t)
  | cons v a ih =>
    have k := popPort (show At P 0 (.take (i+4) 4 4 1) from rfl) (g.left b) (frame (v::a) t)
    have e := popPort (show At P 1 (.take (i+4) 2 2 3) from rfl) (g.left b) (v::frame a t)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*a.length),Nat.add_assoc]
    cases v with
    | false =>
      exact ((k.join e).join (putPort (show At P 2 (.put (j+4) false 0) from rfl)
        (g.right (frame a t)) b)).join (ih (false::b))
    | true =>
      exact ((k.join e).join (putPort (show At P 3 (.put (j+4) true 0) from rfl)
        (g.right (frame a t)) b)).join (ih (true::b))

theorem fetchAt (h : PairAt i j F) (a b : Bits) (l : a.length ≤ d) :
    Good d (fetch i j) (F (packetWord a b) []) (F b a) := by
  have u := readLoop h (rev a []) [] b
  rw [undo,revLen,List.length_nil,Nat.add_zero] at u
  exact ⟨u.grow (Nat.succ_le_succ (Nat.mul_le_mul_left 3 l))⟩
#print axioms readLoop
#print axioms fetchAt
end SatReview.Gen.Hist.VM.Forge
