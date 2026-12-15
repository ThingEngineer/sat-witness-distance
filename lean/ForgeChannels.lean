import ForgeChoice
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {i j : Nat}
structure PairAt (i j : Nat) (F : Bits → Bits → Bank) : Prop where
  left : ∀ b, Port i (fun a => F a b)
  right : ∀ a, Port j (F a)

theorem shifted {f : Bits → Bank} (h : Port i f) (w : Bank) :
    Port (i+w.length) (fun a => w++f a) := by
  cases h with
  | intro x h => cases h with
    | intro r e =>
      refine ⟨w++x,r,?_,?_⟩
      · rw [lenCat,e.left,Nat.add_comm]
      · intro b
        dsimp only
        rw [e.right,catLaw]

theorem liftPair {F : Bits → Bits → Bank} (h : PairAt i j F) (w : Bank) :
    PairAt (i+w.length) (j+w.length) (fun a b => w++F a b) :=
  ⟨fun b => shifted (h.left b) w,fun a => shifted (h.right a) w⟩

def lin (m k : Nat) : Budget (fun d => m*d+k) :=
  ((Budget.fixed m).mul Budget.size).add (Budget.fixed k)
def wipe (i : Nat) : Block := ⟨empty (i+4),_,lin 1 1⟩

theorem clearAt {d : Nat} (x : Bank) (a : Bits) (r : Bank) (l : a.length ≤ d) :
    Good d (wipe x.length) (x++(a::r)) (x++([]::r)) := by
  have u : a.length+1 ≤ 1*d+1 := by rw [Nat.one_mul]; exact Nat.succ_le_succ l
  exact ⟨(emptyRun (arena x) a r).grow u⟩
#print axioms shifted
#print axioms liftPair
#print axioms clearAt
end SatReview.Gen.Hist.VM.Forge
