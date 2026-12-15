import DirectPhysical
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- No assumptions on the instructions occupying the voting block.
def linkedClock (c : Clock) (L : Nat) :=
  (dispatchBudget L (driverClock c L) ⟨0,0⟩).clock

theorem dispatchDirect {c : Clock} {L : Nat} {x y b : Bits} {j : Nat} (V : Listing) (k : Nat)
    (h : Selector.choose L y = false) (l : j ≤ leading x)
    (u : y.length ≤ packetClock.bound x.length) (a : b.length ≤ c.bound x.length) :
    Route (Selector.dispatch L code V) (sliced 0 x y b j (zeros (k+5))) ((linkedClock c L).bound x.length)
      (trialReturn (Selector.dispatch L code V) (k+6) j x (recover y b)) := by
  let H : Head := ⟨x,y,b,tally j⟩
  have p := (selectRun L H (zeros k)).grow (monotoneClock (selectClock L) u)
  have z : H.y = y := rfl
  rw [z,h] at p
  have i := directRun code V H (zeros k) (k+6) j _ (recover y b)
    ((implementation c L k).right x j y b h l u a)
  have q := Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.le_add_right ((driverClock c L).bound x.length) ((Clock.mk 0 0).bound x.length)) 1) 1
  exact (follow p (i.weaken q)).weaken ((dispatchBudget L (driverClock c L) ⟨0,0⟩).covers _)

theorem projectRoute {c d : Clock} {C : Listing} {k j : Nat} {v : Reply} {x y b : Bits}
    (l : j ≤ leading x) (h : y.length ≤ packetClock.bound x.length)
    (t : b.length ≤ c.bound x.length)
    (a : Route C (sliced 0 x y b j (zeros k)) (d.bound x.length) (trialReturn C (k+1) j x v)) :
    Route (finish C) (sliced 0 x y b j (zeros k)) ((finishBudget c d).clock.bound x.length)
      (trialReturn (finish C) (k+1) j x (Aff.projection (leading x) v)) := by
  have s := resultSize (d:=d) (c:=c) l h t a
  have r := shiftRoute (finishParts C).left a
  have p := finishRun C (k+1) j x v
  have e : moved 0 (trialReturn C (k+1) j x v) = trialReturn C (k+1) j x v := by
    unfold moved
    rw [Nat.zero_add]
  rw [e] at r
  have u := Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right s 1)
    (6*x.length+2+1)) (2*x.length+1)
  exact (r.join p).weaken (Nat.le_trans
    (Nat.add_le_add_left (Nat.add_le_add_right u 1) _) ((finishBudget c d).covers _))
#print axioms dispatchDirect
#print axioms projectRoute
end SatReview.Gen.Hist.VM.Direct
