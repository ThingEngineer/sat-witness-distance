import EmitAnchor
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def restoreKey := fetch 5 1 ;; spill 1 11 ;; put 11 true ;; wipe 1

theorem restoreOne {d : Nat} (k g u o : Bits) (r : Bank) (l : k.length ≤ d) :
    Forge.Walk d 5 restoreKey 1 (drain g (token k u) o r) (drain g u (token k o) r) := by
  have f := fetchAt (i:=5) (j:=1) (F:=fun U V => g::V::[]::[]::[]::U::[]::[]::[]::[]::[]::o::[]::[]::r)
    ⟨fun V => ⟨[g,V,[],[],[]],[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g],[]::[]::[]::U::[]::[]::[]::[]::[]::o::[]::[]::r,rfl,fun _ => rfl⟩⟩ k u l
  have s := saveAt (i:=1) (j:=11) (F:=fun U V => g::U::[]::[]::[]::u::[]::[]::[]::[]::[]::V::[]::[]::r)
    ⟨fun V => ⟨[g],[]::[]::[]::u::[]::[]::[]::[]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,U,[],[],[],u,[],[],[],[],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩ k o l
  have w := write d [g,k,[],[],[],u,[],[],[],[],[]] (packetWord k o) ([]::[]::r) true
  have q := clearAt [g] k ([]::[]::[]::u::[]::[]::[]::[]::[]::(token k o)::[]::[]::r) l
  exact Forge.once [g,[],[],[],[]] (packetWord k u) ([]::[]::[]::[]::[]::o::[]::[]::r) (f.next (s.next (w.next q)))

theorem restoreAll {d : Nat} (xs : Signals) (h : Small xs d) (g u : Bits) (ys : Bus) (r : Bank) :
    Forge.Walk d 5 restoreKey xs.length (drain g (pending xs u) (ownerBits ys) r)
      (drain g u (ownerBits (xs.map liftA ++ ys)) r) := by
  induction xs generalizing u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a := ih (fun y e => h y (List.Mem.tail _ e)) (token (outKey x) u)
    exact a.append (restoreOne (outKey x) g u (ownerBits (xs.map liftA ++ ys)) r
      (h x (List.Mem.head _)))
#print axioms restoreOne
#print axioms restoreAll
end SatReview.Gen.Hist.VM.Emit
