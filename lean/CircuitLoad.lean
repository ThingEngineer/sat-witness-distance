import CircuitCopy
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem loadOk {d : Nat} (es : Entries) (a : Args) (g b : Bits) (r : Bank)
    (p : (Ledger.tape es).length ≤ d) (h : Emit.Fits a d) :
    Good d Circuit.load (desk es (fields a g) b r) (Circuit.loaded es a g b r) := by
  let x := digitsOf a.a
  let y := digitsOf a.b
  let z := digitsOf a.c
  let w := digitsOf a.z
  let t := Ledger.tape es
  let s := polar a g
  let zt := packetWord w s
  let yt := packetWord z zt
  let xt := packetWord y yt
  let u := [Circuit.value es a.a]
  let v := [Circuit.value es a.b]
  let m := [Circuit.value es a.c]
  have l := (keyOk es x xt (b::[]::[]::[]::r) h.a p).next
    ((copy0 d es x xt b (Circuit.value es a.a) ([]::[]::r)).next
      (clearAt [[]] x ([]::[]::[]::[]::t::xt::b::u::[]::[]::r) h.a))
  have k := (keyOk es y yt (b::u::[]::[]::r) h.b p).next
    ((copy1 d es y yt b u (Circuit.value es a.b) ([]::r)).next
      (clearAt [[]] y ([]::[]::[]::[]::t::yt::b::u::v::[]::r) h.b))
  exact l.next (k.next ((keyOk es z zt (b::u::v::[]::r) h.c p).next
    ((copy2 d es z zt b u v (Circuit.value es a.c) r).next
      (lastOk z w t s (b::u::v::m::r) h.z))))
#print axioms loadOk
end SatReview.Gen.Hist.VM.Circuit
