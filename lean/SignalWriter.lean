import SignalLoop
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def code := zeroBit ;; put 2 true ;; put 2 true ;; eat 4 ;; each 4 body
def input (g : Bits) (i k : Nat) (r : Bank) :=
  g::valKey i::[]::[]::Roster.ticks (k+1)::r
def fee : Budget (fun s => cap s s) :=
  ((Budget.fixed 2).mul ((together Budget.size Budget.size).add (Budget.fixed 1))).add
    (Budget.fixed 1)
def writer : Piece := ⟨code.code,(applyBudget (Forge.price code) fee).clock⟩
theorem runCode {e i k : Nat} (g : Bits) (r : Bank)
    (p : 0 < i) (u : i ≤ g.length) (l : k ≤ e) :
    Executes writer (input g i k r) (state e i k g [] r) := by
  let s := Flow.mass (input g i k r)
  let d := cap s s
  have t : i ≤ s := Nat.le_trans u (Flow.field (x:=input g i k r) (.head _))
  have h : (Roster.ticks (k+1)).length ≤ s := by
    apply Flow.field (x:=input g i k r)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [Roster.ticks,markersLen] at h
  have z : k ≤ s := Nat.le_trans (Nat.le_succ k) (Nat.le_trans (Nat.le_add_right _ _) h)
  have b : cap i k ≤ d := Nat.succ_le_succ (Nat.mul_le_mul_left 2
    (Nat.succ_le_succ (Nat.add_le_add t z)))
  have a : s ≤ d := by
    have v := Nat.mul_le_mul_right (s+s+1) (show 1 ≤ 2 from by decide)
    rw [Nat.one_mul] at v
    exact Nat.le_trans (Nat.le_add_right s s) (Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans v (Nat.le_succ _)))
  let x := Roster.ticks (k+1)
  have y : Good d code (input g i k r) (state e i k g [] r) :=
    (lower d p g ([]::[]::x::r)).next ((write d [g,digit i] [] ([]::x::r) true).next
      ((write d [g,digit i] [true] ([]::x::r) true).next
      ((dropBit d [g,digit i,valKey 1,[]] (Roster.ticks k) r true).next
      (loop g r l b (Nat.le_trans z a)))))
  exact y.sound.grow (Nat.le_trans (code.paid.covers d)
    ((applyBudget (Forge.price code) fee).covers s))
#print axioms runCode
end SatReview.Gen.Hist.VM.Signal
