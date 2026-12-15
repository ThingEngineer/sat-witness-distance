import PruneDecision
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Sift
def accept (b : Bool) := Sift.accept (!b)
def step := Forge.fork 1 Retain.accept ;; increment 2
variable {d i : Nat}
theorem discard (k : Nat) (v t c : Bits) (r : Bank) (l : i ≤ d) :
    Forge.Walk d 0 Retain.step 1 (Sift.desk (k+1) (false::v) i t c r)
      (Sift.desk k v (i+1) t c r) := by
  let w := Roster.ticks k
  have a := chooseBit [w] v (Forge.binary i::t::c::r) false Retain.accept (idle d _)
  exact once [] w _ (a.next (incrementOk l [w,v] (t::c::r)))
theorem retain (k : Nat) (v t c : Bits) (r : Bank) (l : i ≤ d) :
    Forge.Walk d 0 Retain.step 1 (Sift.desk (k+1) (true::v) i t c r)
      (Sift.desk k v (i+1) (true::putNumber i t) (true::c) r) := by
  let w := Roster.ticks k
  let x := Forge.binary i
  let y := putNumber i t
  have a := saveAt (i:=2) (j:=3) (F:=fun U V => w::v::U::V::c::r)
    ⟨fun V => ⟨[w,v],V::c::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[w,v,U],c::r,rfl,fun _ => rfl⟩⟩ x t (Nat.le_trans (binSize i) l)
  have g := a.next ((Forge.write d [w,v,x] y (c::r) true).next
    (Forge.write d [w,v,x,true::y] c r true))
  have u := chooseBit [w] v (x::t::c::r) true Retain.accept g
  exact once [] w _ (u.next (incrementOk l [w,v] ((true::y)::(true::c)::r)))

#print axioms discard
#print axioms retain
end SatReview.Gen.Hist.VM.Retain
