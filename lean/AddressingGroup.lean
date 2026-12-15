import AddressingShift
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def group := put 2 false ;; Start.twin 7 5 ;; each 5 Fetch ;; Shift ;; Columns.reverseCode
def takeOne : Piece := ⟨group.code,Forge.price group⟩
def divided (g i : Bits) (xs : Signals) (k c : Nat) (r : Bank) :=
  Columns.stack g i [] (outputBits (xs.take k) [])
    ([]::outputBits (xs.drop k) []::Roster.ticks k::Roster.ticks c::r)
theorem groupOk (g i : Bits) (xs : Signals) (k c : Nat) (r : Bank) (h : k ≤ xs.length) :
    Executes takeOne (initial g i xs k c r) (divided g i xs k c r) := by
  let x := initial g i xs k c r
  let d := Flow.mass x
  let t := Roster.ticks k
  let y := outputBits xs []
  let z := outputBits (xs.drop k) []
  let v := pending (xs.take k) [false]
  let u := Roster.ticks c::r
  have a : (outputBits xs []).length ≤ d := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have b : (Roster.ticks k).length ≤ d := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have w := bounds xs k h a
  have l := Character.marks b
  have e := write d [g,i] [] ([]::y::[]::[]::t::u) false
  have p := twinOk (i:=6) (j:=4) (F:=fun U V => i::[false]::[]::y::V::[]::U::u)
    ⟨fun V => ⟨[i,[false],[],y,V,[]],u,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[false],[],y],[]::U::u,rfl,fun _ => rfl⟩⟩ t g b
  have m := Forge.Walk.exit [g,i,v,[],z] [] ([]::t::u) (cut xs k g i [false] ([]::t::u) h a) l
  have j := ShiftOk g i v z (t::u) w.right.right
  have f := Columns.reverseOk (xs.take k) g i [] ([]::z::t::u) w.left
    (Nat.le_trans (Nat.le_of_eq w.right.left) l)
  exact Flow.charge (p:=group) (e.next (p.next (m.next (j.next f))))
#print axioms groupOk
end SatReview.Gen.Hist.VM.Addressing
