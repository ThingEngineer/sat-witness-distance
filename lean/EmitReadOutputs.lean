import EmitFinish
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def prepare (g u : Bits) (p : Bool) (r : Bank) : Bank := g::[]::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r
def receiveKey := fetch 0 1 ;; spill 1 5 ;; put 5 true ;; wipe 1 ;; Forge.fork 2 (fun b => put 2 (!b))

theorem receiveOne {d : Nat} (k g u : Bits) (p : Bool) (r : Bank) (l : k.length ≤ d) :
    Forge.Walk d 0 receiveKey 1 (prepare (token k g) u p r) (prepare g (token k u) (!p) r) := by
  have f := fetchAt (i:=0) (j:=1) (F:=fun U V => U::V::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[],V::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[U],[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ k g l
  have s := saveAt (i:=1) (j:=5) (F:=fun U V => g::U::[p]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g],[p]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,U,[p],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ k u l
  have w := write d [g,k,[p],[],[]] (packetWord k u) ([]::[]::[]::[]::[]::[]::[]::[]::r) true
  have z := clearAt [g] k ([p]::[]::[]::(token k u)::[]::[]::[]::[]::[]::[]::[]::[]::r) l
  have i := chooseBit [g,[]] [] ([]::[]::(token k u)::[]::[]::[]::[]::[]::[]::[]::[]::r) p (fun b => put 2 (!b))
    (write d [g,[]] [] ([]::[]::(token k u)::[]::[]::[]::[]::[]::[]::[]::[]::r) (!p))
  exact Forge.once [] (packetWord k g) ([]::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r) (f.next (s.next (w.next (z.next i))))
#print axioms receiveOne
end SatReview.Gen.Hist.VM.Emit
