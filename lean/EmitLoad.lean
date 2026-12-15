import EmitLayout
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def readFields := fetch 0 1 ;; fetch 0 2 ;; fetch 0 3 ;; fetch 0 5 ;;
  Forge.fork 0 (put 6) ;; Forge.fork 0 (put 7) ;; Forge.fork 0 (put 8) ;; Forge.fork 0 (put 9)
theorem readOk {d : Nat} (v : Args) (h : Fits v d) (g s o : Bits) (r : Bank) :
    Good d readFields (ready (fields v g) s o r) (work v g s o r) := by
  let t3 := polar v g
  let t2 := packetWord (digitsOf v.z) t3
  let t1 := packetWord (digitsOf v.c) t2
  let t0 := packetWord (digitsOf v.b) t1
  have f0 := fetchAt (i:=0) (j:=1) (F:=fun U V => U::V::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[],V::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[U],[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (digitsOf v.a) t0 h.a
  have f1 := fetchAt (i:=0) (j:=2) (F:=fun U V => U::(digitsOf v.a)::V::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[],(digitsOf v.a)::V::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(digitsOf v.a)],[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (digitsOf v.b) t1 h.b
  have f2 := fetchAt (i:=0) (j:=3) (F:=fun U V => U::(digitsOf v.a)::(digitsOf v.b)::V::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[],(digitsOf v.a)::(digitsOf v.b)::V::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(digitsOf v.a),(digitsOf v.b)],s::[]::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (digitsOf v.c) t2 h.c
  have f3 := fetchAt (i:=0) (j:=5) (F:=fun U V => U::(digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::V::[]::[]::[]::[]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[],(digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::V::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[U,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s],[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (digitsOf v.z) t3 h.z
  have f6 := chooseBit [] (v.b.pos::v.c.pos::v.z.pos::g) ((digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[]::[]::[]::[]::[]::o::[]::[]::r) v.a.pos (fun b => put 6 b)
    (write d [(v.b.pos::v.c.pos::v.z.pos::g),(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z)] [] ([]::[]::[]::[]::o::[]::[]::r) v.a.pos)
  have f7 := chooseBit [] (v.c.pos::v.z.pos::g) ((digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[]::[]::[]::[]::o::[]::[]::r) v.b.pos (fun b => put 7 b)
    (write d [(v.c.pos::v.z.pos::g),(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos]] [] ([]::[]::[]::o::[]::[]::r) v.b.pos)
  have f8 := chooseBit [] (v.z.pos::g) ((digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[]::[]::[]::o::[]::[]::r) v.c.pos (fun b => put 8 b)
    (write d [(v.z.pos::g),(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos]] [] ([]::[]::o::[]::[]::r) v.c.pos)
  have f9 := chooseBit [] (g) ((digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[]::[]::o::[]::[]::r) v.z.pos (fun b => put 9 b)
    (write d [(g),(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos]] [] ([]::o::[]::[]::r) v.z.pos)
  exact f0.next (f1.next (f2.next (f3.next (f6.next (f7.next (f8.next (f9)))))))
#print axioms readOk
end SatReview.Gen.Hist.VM.Emit
