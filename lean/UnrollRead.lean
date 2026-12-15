import UnrollReverse
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def raw (a : Flow.Data) (g f t : Bits) (r : Bank) :=
  Rebuild.bank a.e a.i a.n a.j a.x g (f::putMap a.m t::r)
def reader : Piece := ⟨readCode.code,Forge.price readCode⟩

theorem readOk (a : Flow.Data) (g f t : Bits) (r : Bank) :
    Executes reader (raw a g f t r) (Cross.start a g (f::t::r)) := by
  let d := Flow.mass (raw a g f t r)
  let j := Roster.ticks a.j
  let m := Roster.ticks a.n
  let i := valKey a.i
  let z := valKey (a.e+1)
  let o := valKey (a.e+2)
  let x := Trial.pack a.x.reverse []
  let q := Forge.binary a.m.q
  let vs := a.m.kept
  let s := putList putNumber vs t
  have h : (putNumber a.m.q s).length ≤ d := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have l := Nat.le_trans (numberMonotone _ _) h
  have w : vs.length ≤ d := Nat.le_trans (Nat.le_trans (Nat.le_succ _)
    (Nat.le_add_right _ _)) (Nat.le_trans (listMinimum putNumber numberMonotone vs t) l)
  have p := HeadOk j g i z o x m f q s r (Nat.le_trans (encodedRoom _ _) h)
  have u := walkIn vs q [] j g i z o x m f t 0 r l
  rw [Nat.zero_add] at u
  have b := Forge.Walk.exit (front q (pile vs []) (Roster.ticks vs.length) j g i z o x m f) t r u w
  have c := backOk vs q t (j::[]::[]::g::i::z::o::[]::[]::[]::x::m::
    []::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) l w
  exact Flow.charge (p.next (b.next c))
#print axioms readOk
end SatReview.Gen.Hist.VM.Unroll
