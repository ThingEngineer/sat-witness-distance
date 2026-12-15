import RoundsExact
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pair (i j : Nat) (r : Bank) := Roster.ticks i::Roster.ticks j::r
def cell (g q : Bits) (v : Bool) (i j : Nat) (r : Bank) :=
  g::q::[Revise.live q]::[v]::LongDiv.pair i j r
def reset := put 5 false ;; each 4 (put 5 true) ;; put 4 false ;; eat 3 ;; put 3 true
def inc (b : Bool) := if b then put 4 true else reset
def tick := Forge.fork 5 inc
variable (d : Nat) (g q : Bits) (r : Bank)
theorem transfer (v : Bool) (i j : Nat) :
    Forge.Walk d 4 (put 5 true) i (cell g q v i j r)
      (cell g q v 0 (i+j) r) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
  | succ i ih =>
    let x := [g,q,[Revise.live q],[v]]
    let a := Roster.ticks i
    have u := Forge.write d (x++[a]) (Roster.ticks j) r true
    have h := (once x a (Roster.ticks j::r) u).append (ih (j+1))
    rw [Nat.add_comm 1] at h
    rw [Nat.succ_add]
    exact h
theorem wrap {i : Nat} (h : i ≤ d) :
    Good d tick (cell g q false i 0 r) (cell g q true 0 i r) := by
  let x := [g,q,[Revise.live q]]
  let y := x++[[false]]
  let z := Roster.ticks i
  have a := Forge.write d (y++[z]) [] r false
  have b := Forge.Walk.exit y [] (z::r) (transfer d g q r false i 0) h
  have c := Forge.write d y [] (z::r) false
  have f := dropBit d x [] ([false]::z::r) false
  have u := Forge.write d x [] ([false]::z::r) true
  exact chooseBit (y++[z]) [] r false inc (a.next (b.next (c.next (f.next u))))
theorem up (v : Bool) (i j : Nat) :
    Good d tick (cell g q v i (j+1) r) (cell g q v (i+1) j r) := by
  let x := [g,q,[Revise.live q],[v]]
  exact chooseBit (x++[Roster.ticks i]) (Roster.ticks j) r true inc
    (Forge.write d x (Roster.ticks i) (Roster.ticks j::r) true)
#print axioms transfer
#print axioms wrap
#print axioms up
end SatReview.Gen.Hist.VM.LongDiv
