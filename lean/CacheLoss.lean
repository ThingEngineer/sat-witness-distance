import StreamLoss
namespace SatReview.Gen.Hist
open Names
def cached (c hi : Nat) (a : Env) :=
  (a 0, (List.range (hi-c)).map (fun i => a (c+i)))
def cachedEnv (c : Nat) (v : Bool × List Bool) : Env := fun i =>
  if i < c then v.fst else v.snd.getD (i-c) false

theorem cacheRead (c hi : Nat) (a : Env) (i : Nat) (lo : c ≤ i) (lt : i < hi) :
    cachedEnv c (cached c hi a) i = a i := by
  have b : i-c < hi-c := Rank.cancelLt (a:=c) (by
    rw [widthSplit lo,widthSplit (Nat.le_trans lo (Nat.le_of_lt lt))]
    exact lt)
  unfold cachedEnv cached
  rw [if_neg (fun h => Nat.not_le_of_gt h lo)]
  exact (rangeGet (fun j => a (c+j)) false (hi-c) [] _ b).trans (congrArg a (widthSplit lo))

theorem cacheSlot (c hi : Nat) (a : Env) (z : Bool) (x : Wire) (pos : 0 < c) (lt : x.id < hi) :
    slotLoss (cachedEnv c (cached c hi a)) c z x = slotLoss a c z x := by
  have h : cachedEnv c (cached c hi a) 0 = a 0 := if_pos pos
  unfold slotLoss
  rw [h]
  cases Nat.lt_or_ge x.id c with
  | inl l => rw [if_pos l,if_pos l]
  | inr g => rw [cacheRead c hi a x.id g lt]

def cachedLoss : Forecast := fun d z t =>
  let c := cutoff d
  let v := cached c (record d).next (scoreEnv d t)
  stream (cachedEnv c v) c (extend _ z) 0 (owners d) 0

theorem cacheEq (d : Input) (z : Word (owners d).length) (t : Nat) :
    cachedLoss d z t = compute d z t := by
  unfold cachedLoss compute
  dsimp only
  rw [streamExact,streamExact]
  apply congrArg (fun x => 0+x)
  apply sumCongr
  intro i hi
  exact cacheSlot _ _ _ _ _ (rankScope d).right (ownerRange d ⟨i,hi⟩)

theorem cachedCorrect {d : Input} (o : LayoutOK d) (z : Word (owners d).length) (t : Nat) :
    predicts d z t (cachedLoss d z t) := by
  rw [cacheEq]
  exact computeCorrect o z t

#print axioms cacheRead
#print axioms cacheSlot
#print axioms cacheEq
#print axioms cachedCorrect
end SatReview.Gen.Hist
