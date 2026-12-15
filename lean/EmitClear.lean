import EmitLoad
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def eraseFields := wipe 1 ;; wipe 2 ;; wipe 3 ;; wipe 5 ;; eat 6 ;; eat 7 ;; eat 8 ;; eat 9
theorem eraseOk {d : Nat} (v : Args) (h : Fits v d) (g s o : Bits) (r : Bank) :
    Good d eraseFields (work v g s o r) (ready g s o r) := by
  have f0 := clearAt [g] (digitsOf v.a) ((digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) h.a
  have f1 := clearAt [g,[]] (digitsOf v.b) ((digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) h.b
  have f2 := clearAt [g,[],[]] (digitsOf v.c) (s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) h.c
  have f3 := clearAt [g,[],[],[],s] (digitsOf v.z) ([v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) h.z
  have f4 := dropBit d [g,[],[],[],s,[]] [] ([v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.a.pos
  have f5 := dropBit d [g,[],[],[],s,[],[]] [] ([v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) v.b.pos
  have f6 := dropBit d [g,[],[],[],s,[],[],[]] [] ([v.z.pos]::[]::o::[]::[]::r) v.c.pos
  have f7 := dropBit d [g,[],[],[],s,[],[],[],[]] [] ([]::o::[]::[]::r) v.z.pos
  exact f0.next (f1.next (f2.next (f3.next (f4.next (f5.next (f6.next (f7)))))))
#print axioms eraseOk
end SatReview.Gen.Hist.VM.Emit
