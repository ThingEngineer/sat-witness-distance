import AffineOut
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def frontClock : Clock := ⟨52,2⟩
def exportClock : Clock := ⟨1208,4⟩
def standaloneClock : Clock := ⟨2163,4⟩

theorem frontBound {s n : Nat} (h : n ≤ s) :
    readTime s + sliceTime n ≤ frontClock.bound s := by
  have p := Nat.succ_pos s
  have a := atUnit (Nat.le_succ s)
  have b := atUnit (Nat.le_trans h (Nat.le_succ _))
  have o := atConst p 1 1
  have e := atConst p 1 2
  have v := atPlus (atFactor 2 a) o
  have w := atFactor 3 a
  have read := atPlus (atPlus (atPlus (atPlus v (atPlus w (atConst p 2 1))) v) (atPlus w o)) v
  have u := atPlus (atFactor 2 b) o
  have g := atPlus (atFactor 5 b) (atConst p 4 1)
  have l : 1 ≤ 2 := by decide
  have ct := atPlus (atDegree p (atPlus u g) l)
    (atPlus (atTimes (atPlus (atConst p 2 1) g) b) e)
  have t := atUnit (Nat.succ_le_succ h)
  have sq := atTimes t t
  have st := atPlus (atPlus (atPlus ct (atPlus (atFactor 3 sq) e))
    (atPlus (atFactor 2 sq) e)) (atDegree p u l)
  exact atPlus (atDegree p read l) st

theorem exportRun (x y b : Bits) (j s : Nat) (l : x.length ≤ s)
    (t : y.length ≤ packetClock.bound s) (h : b.length ≤ s) (i : j ≤ s) :
    Runs outCode (sliced 0 x y b j (zeros 3)).data (exportClock.bound s) (y::zeros 8) := by
  have v := clearInput x (y::b::tally j::zeros 5)
  have u := clearUnused y b (tally j::zeros 5)
  have w := clearLevel y j (zeros 5)
  have a := outSave y [] (zeros 6)
  have z := outRestore (rev y []) [] (zeros 6)
  rw [undo,revLen,List.length_nil,Nat.add_zero] at z
  have p := Nat.succ_pos s
  have e := atConst p 1 4
  have d : 1 ≤ 4 := by decide
  have k {n : Nat} (r : n ≤ s) := atPlus (atDegree p (atUnit (Nat.le_trans r (Nat.le_succ _))) d) e
  have y0 : PolyAt (s+1) 300 4 y.length := t
  have m := atPlus (atFactor 2 y0) e
  exact ((((v.join u).join w).join a).join z).weaken
    (atPlus (atPlus (atPlus (atPlus (k l) (k h)) (k i)) m) m)
#print axioms frontBound
#print axioms exportRun
end SatReview.Gen.Hist.VM.Aff
