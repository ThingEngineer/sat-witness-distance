import SelectMeter
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def thresholdCode (L : Nat) :=
  connect (connect (connect (connect measureCode (loadBits 4 (factorWord L))) multiply)
    clearCode) compareCode

def thresholdTime (u : Nat) :=
  u+1+(2*u+1)+u + loopCost (addTime u+1) u + (u+1+(u+1)) + compareTime u u

def pick (L w n : Nat) := enough ((w+w)*square L) n

theorem productVal (L w : Nat) :
    val (times (factorWord L) w []) = (w+w)*square L := by
  rw [timesVal,factorVal,Nat.mul_comm (2*square L) w,← Rank.reassoc w 2,
    Nat.mul_succ w 1,Nat.mul_one]
  rfl

theorem thresholdRun (h : Head) (a : Bits) (L s n : Nat) (r : Bank) (u : Nat)
    (v : s ≤ u) (e : n ≤ u) (z : (factorWord L).length+a.length ≤ u) :
    Runs (thresholdCode L) (work h a [] s 0 (tally n::r)) (thresholdTime u)
      (result h (pick L a.length n) r) := by
  let f := factorWord L
  let w := a.length
  let b := times f w []
  let t := tally n::r
  have g := Nat.le_trans (Nat.le_add_right _ _) z
  have l := Nat.le_trans (Nat.le_add_left _ _) z
  have i : Runs measureCode (work h a [] s 0 t) (u+1+(2*u+1)) (work h [] [] w 0 t) :=
    ((discardScale h a s t).join (measure h a 0 t)).weaken
      (Nat.add_le_add (Nat.succ_le_succ v) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)))
  have p := (loadRun [h.x,h.y,h.tape,h.level] ([]::[]::[]::tally w::[]::t) f).grow g
  have m := (multiplyRun h f [] w 0 t u f.length (Nat.le_refl _) (Nat.zero_le _) z).grow
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ l))
  have y : Runs clearCode (work h f b 0 w t) (u+1+(u+1)) (work h [] b 0 0 t) :=
    ((dropFactor h f b w t).join (dropWidth h b w t)).weaken
      (Nat.add_le_add (Nat.succ_le_succ g) (Nat.succ_le_succ l))
  have q : b.length ≤ u := Nat.le_trans
    (timesWidth (a:=f) (b:=[]) (Nat.le_refl f.length) (Nat.zero_le _) w) z
  have j := (compareRun h (times (factorWord L) w []) n r u q e).grow
    (Nat.add_le_add_right (Nat.mul_le_mul_left (decTime u) e) (endTime u))
  rw [productVal] at j
  exact (((i.thenRun p).thenRun m).thenRun y).thenRun j
#print axioms productVal
#print axioms thresholdRun
end SatReview.Gen.Hist.VM.Selector
