import RetainScan
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Sift
def start := put 3 false ;; put 4 false ;; each 0 Retain.step ;; wipe 2
def code := Retain.start ;; Sift.finish
def machine : Piece := ⟨Retain.code.code,Forge.price Retain.code⟩
theorem keep {xs : List Nat} (p : 0 < xs.length) : nonempty xs = xs := by
  cases xs with
  | nil => cases p
  | cons => rfl
theorem beginOk {d k : Nat} (f : Nat → Bool) (z : Bits) (r : Bank) (l : k ≤ d) :
    Good d Retain.start (Sift.input (serialize k f) k z r)
      (Sift.state (stack (gather f 0 k) [false]) (Roster.ticks (gather f 0 k).length) z r) := by
  let v := serialize k f
  let w := Roster.ticks k
  let xs := gather f 0 k
  let t := stack xs [false]
  let c := Roster.ticks xs.length
  have a := Forge.write d [w,v,[]] [] ([]::z::r) false
  have b := Forge.write d [w,v,[],[false]] [] (z::r) false
  have h := Retain.scan f 0 k 0 [false] (z::r) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add k)) l)
  rw [Sift.first,Nat.zero_add,Nat.zero_add] at h
  have j := Forge.Walk.exit [] [] ([]::Forge.binary k::t::c::z::r) h l
  have u := clearAt [[],[]] (Forge.binary k) (t::c::z::r) (Nat.le_trans (binSize k) l)
  exact a.next (b.next (j.next u))
theorem execute (f : Nat → Bool) (k : Nat) (p : 0 < (gather f 0 k).length) (z : Bits) (r : Bank) :
    Executes Retain.machine (Sift.input (serialize k f) k z r) (Sift.result (gather f 0 k) z r) := by
  let x := Sift.input (serialize k f) k z r
  have l := Character.marks (k:=k) (Flow.field (x:=x) (.head _))
  have b : Sift.fits (Flow.mass x) (gather f 0 k) := by
    intro i h
    have u := gatherBound f 0 k i h
    rw [Nat.zero_add] at u
    exact Nat.le_trans (Nat.le_of_lt u) l
  have z1 := Flow.charge ((Retain.beginOk f z r l).next (Sift.finishOk _ b (Nat.le_trans (gatherShape f 0 k).left l) z r))
  rw [keep p] at z1
  exact z1

#print axioms keep
#print axioms beginOk
#print axioms execute
end SatReview.Gen.Hist.VM.Retain
