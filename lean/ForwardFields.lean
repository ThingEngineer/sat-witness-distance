import LedgerVote
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def signs := polarity false .z ;; polarity false .c ;; polarity false .b ;; polarity false .a
theorem signsOk (d : Nat) (v : Args) (g s o : Bits) (r : Bank) :
    Good d Forward.signs (work v g s o r) (work v g (polar v s) o r) := by
  have z := signOk d v .z false g s o r
  have c := signOk d v .c false g (v.z.pos::s) o r
  have b := signOk d v .b false g (v.c.pos::v.z.pos::s) o r
  have a := signOk d v .a false g (v.b.pos::v.c.pos::v.z.pos::s) o r
  exact z.next (c.next (b.next a))
def keys := spill 5 4 ;; spill 3 4 ;; spill 2 4 ;; spill 1 4
theorem keysOk {d : Nat} (v : Args) (h : Emit.Fits v d) (g s o : Bits) (r : Bank) :
    Good d keys (work v g (polar v s) o r) (work v g (fields v s) o r) := by
  have h0 := saveAt (i:=5) (j:=4) (F:=fun U V => g::(digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::V::U::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),V],[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c)],U::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩ ((digitsOf v.z)) ((polar v s)) (h.z)
  have h1 := saveAt (i:=3) (j:=4) (F:=fun U V => g::(digitsOf v.a)::(digitsOf v.b)::U::V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[g,(digitsOf v.a),(digitsOf v.b)],V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(digitsOf v.a),(digitsOf v.b),U],(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩ ((digitsOf v.c)) (packetWord ((digitsOf v.z)) ((polar v s))) (h.c)
  have h2 := saveAt (i:=2) (j:=4) (F:=fun U V => g::(digitsOf v.a)::U::(digitsOf v.c)::V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[g,(digitsOf v.a)],(digitsOf v.c)::V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,(digitsOf v.a),U,(digitsOf v.c)],(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩ ((digitsOf v.b)) (packetWord ((digitsOf v.c)) (packetWord ((digitsOf v.z)) ((polar v s)))) (h.b)
  have h3 := saveAt (i:=1) (j:=4) (F:=fun U V => g::U::(digitsOf v.b)::(digitsOf v.c)::V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[g],(digitsOf v.b)::(digitsOf v.c)::V::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,(digitsOf v.b),(digitsOf v.c)],(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩ ((digitsOf v.a)) (packetWord ((digitsOf v.b)) (packetWord ((digitsOf v.c)) (packetWord ((digitsOf v.z)) ((polar v s))))) (h.a)
  exact h0.next (h1.next (h2.next (h3)))
def save := Forward.signs ;; keys ;; put 4 true
theorem saveOk {d : Nat} (v : Args) (h : Emit.Fits v d) (g s o : Bits) (r : Bank) :
    Good d Forward.save (work v g s o r) (work v g (true::fields v s) o r) :=
  (signsOk d v g s o r).next ((keysOk v h g s o r).next (signMarker d v g _ o r))
#print axioms signsOk
#print axioms keysOk
#print axioms saveOk
end SatReview.Gen.Hist.VM.Forward
