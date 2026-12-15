import SiftSpec
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def accept (b : Bool) := if b then pass else spill 2 3 ;; put 3 true ;; put 4 true
def step := Forge.fork 1 accept ;; increment 2
def desk (k : Nat) (v : Bits) (i : Nat) (t c : Bits) (r : Bank) :=
  Roster.ticks k::v::Forge.binary i::t::c::r
variable {d i : Nat}
theorem yes (k : Nat) (v t c : Bits) (r : Bank) (l : i ≤ d) :
    Forge.Walk d 0 step 1 (desk (k+1) (true::v) i t c r)
      (desk k v (i+1) t c r) := by
  let w := Roster.ticks k
  have a := chooseBit [w] v (Forge.binary i::t::c::r) true accept (idle d _)
  exact once [] w _ (a.next (incrementOk l [w,v] (t::c::r)))
theorem no (k : Nat) (v t c : Bits) (r : Bank) (l : i ≤ d) :
    Forge.Walk d 0 step 1 (desk (k+1) (false::v) i t c r)
      (desk k v (i+1) (true::putNumber i t) (true::c) r) := by
  let w := Roster.ticks k
  let x := Forge.binary i
  let y := putNumber i t
  have a := saveAt (i:=2) (j:=3) (F:=fun U V => w::v::U::V::c::r)
    ⟨fun V => ⟨[w,v],V::c::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[w,v,U],c::r,rfl,fun _ => rfl⟩⟩ x t (Nat.le_trans (binSize i) l)
  have g := a.next ((Forge.write d [w,v,x] y (c::r) true).next
    (Forge.write d [w,v,x,true::y] c r true))
  have u := chooseBit [w] v (x::t::c::r) false accept g
  exact once [] w _ (u.next (incrementOk l [w,v] ((true::y)::(true::c)::r)))
#print axioms yes
#print axioms no
end SatReview.Gen.Hist.VM.Sift
