import EmitPins
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def invert (b t : Bool) := if t then !b else b
def readSign (i : Nat) (t : Bool) :=
  Forge.fork i (fun b => put i b ;; put 4 (invert b t))
def polarity (t : Bool) : Pin → Forge.Block
  | .a => readSign 6 t
  | .b => readSign 7 t
  | .c => readSign 8 t
  | .z => readSign 9 t
  | .base => put 4 (invert true t)

theorem signOk (d : Nat) (v : Args) (p : Pin) (t : Bool) (g s o : Bits) (r : Bank) :
    Good d (polarity t p) (work v g s o r)
      (work v g (invert (wire v p).pos t::s) o r) := by
  have f (b : Bool) := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c)] s ((digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) (invert b t)
  cases p with
  | a =>
    have u := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z)] [] ([v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.a.pos
    exact chooseBit [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z)] [] ([v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.a.pos
      (fun b => put 6 b ;; put 4 (invert b t)) (u.next (f _))
  | b =>
    have u := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos]] [] ([v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.b.pos
    exact chooseBit [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos]] [] ([v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.b.pos
      (fun b => put 7 b ;; put 4 (invert b t)) (u.next (f _))
  | c =>
    have u := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos]] [] ([v.z.pos]::[]::o::[]::[]::r) v.c.pos
    exact chooseBit [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos]] [] ([v.z.pos]::[]::o::[]::[]::r) v.c.pos
      (fun b => put 8 b ;; put 4 (invert b t)) (u.next (f _))
  | z =>
    have u := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos]] [] ([]::o::[]::[]::r) v.z.pos
    exact chooseBit [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos]] [] ([]::o::[]::[]::r) v.z.pos
      (fun b => put 9 b ;; put 4 (invert b t)) (u.next (f _))
  | base => exact f true

theorem signMarker (d : Nat) (v : Args) (g s o : Bits) (r : Bank) :
    Good d (put 4 true) (work v g s o r) (work v g (true::s) o r) :=
  write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c)] s ((digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) true
#print axioms signOk
#print axioms signMarker
end SatReview.Gen.Hist.VM.Emit
