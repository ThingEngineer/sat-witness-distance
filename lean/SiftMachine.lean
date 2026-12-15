import SiftReturn
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def start := put 3 false ;; put 4 false ;; each 0 step ;; wipe 2
def input (v : Bits) (k : Nat) (z : Bits) (r : Bank) := Roster.ticks k::v::[]::[]::[]::z::r
def code := Sift.start ;; Sift.finish
def machine : Piece := ⟨Sift.code.code,Forge.price Sift.code⟩
theorem first (f : Nat → Bool) (k : Nat) : stream f 0 k = serialize k f := by
  apply Direct.serialEq
  intro i _
  rw [Nat.zero_add]
theorem beginOk {d k : Nat} (f : Nat → Bool) (z : Bits) (r : Bank) (l : k ≤ d) :
    Good d Sift.start (Sift.input (serialize k f) k z r)
      (state (stack (raw f 0 k) [false]) (Roster.ticks (raw f 0 k).length) z r) := by
  let v := serialize k f
  let w := Roster.ticks k
  let xs := raw f 0 k
  let t := stack xs [false]
  let c := Roster.ticks xs.length
  have a := Forge.write d [w,v,[]] [] ([]::z::r) false
  have b := Forge.write d [w,v,[],[false]] [] (z::r) false
  have h := scan f 0 k 0 [false] (z::r) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add k)) l)
  rw [first,Nat.zero_add,Nat.zero_add] at h
  have j := Forge.Walk.exit [] [] ([]::Forge.binary k::t::c::z::r) h l
  have u := clearAt [[],[]] (Forge.binary k) (t::c::z::r) (Nat.le_trans (binSize k) l)
  exact a.next (b.next (j.next u))
theorem execute (f : Nat → Bool) (k : Nat) (p : 0 < k) (z : Bits) (r : Bank) :
    Executes machine (Sift.input (serialize k f) k z r) (result (Sift.selected f k) z r) := by
  let x := Sift.input (serialize k f) k z r
  have l := Character.marks (k:=k) (Flow.field (x:=x) (.head _))
  have b : fits (Flow.mass x) (raw f 0 k) := by
    intro i h
    have u := gatherBound (fun j => !(f j)) 0 k i h
    rw [Nat.zero_add] at u
    exact Nat.le_trans (Nat.le_of_lt u) l
  rw [← fallback f k p]
  exact Flow.charge ((beginOk f z r l).next (finishOk _ b (Nat.le_trans (Sift.length f 0 k) l) z r))
#print axioms first
#print axioms beginOk
#print axioms execute
end SatReview.Gen.Hist.VM.Sift
