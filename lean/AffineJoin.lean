import AffineCore
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def precompute (F : RecoveryFn) : RecoveryFn :=
  fun x j a b => F x j (assembled x a (j+1)) b

def joinedBudget (d : Clock) := (clockBudget queryClock).add (clockBudget d)

theorem packetExit (P C : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    moved P.length (trialReturn C k j x v) =
      trialReturn (connect P C) k j x v := by
  have l : (connect P C).length = P.length+C.length := by
    rw [connect,lenCat,mapLen,mapLen]
  cases v <;> unfold trialReturn <;> dsimp only <;> rw [l] <;> rfl

theorem packetJoin {P C : Listing} {x a y b : Bits} {j k t u : Nat} {r : Bank} {v : Reply}
    (f : Route P (sliced 0 x a b j r) t (sliced P.length x y b j r))
    (g : Route C (sliced 0 x y b j r) u (trialReturn C k j x v)) :
    Route (connect P C) (sliced 0 x a b j r) (t+u) (trialReturn (connect P C) k j x v) := by
  have z := placed (connect P C)
  unfold connect at z
  have parts := placedParts z
  have i := parts.right
  rw [mapLen,Nat.zero_add] at i
  have w := shiftRoute (P:=connect P C) (p:=P.length) i g
  rw [packetExit] at w
  have e : moved 0 (sliced P.length x y b j r) = sliced P.length x y b j r := by
    unfold moved
    rw [Nat.zero_add]
  have a0 := shiftRoute (P:=connect P C) (p:=0) parts.left f
  rw [e] at a0
  exact a0.join w

theorem joinedRuns {c d : Clock} {C : Listing} {k : Nat} {F : RecoveryFn}
    (h : PacketRuns c C k d F) :
    CoreRuns c (connect generator C) (k+3) (joinedBudget d).clock (precompute F) := by
  refine ⟨fun x j a => h.left x j _,?_⟩
  intro x j a b l u t
  have v := packetJoin (r:=zeros (k+3)) (generatorTimed x a b j (zeros k) l u)
    (h.right x j _ b l (queryBounds l u).left t)
  exact v.weaken ((joinedBudget d).covers _)
#print axioms packetExit
#print axioms packetJoin
#print axioms joinedRuns
end SatReview.Gen.Hist.VM.Aff
