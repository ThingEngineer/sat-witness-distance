import ForgeMachine
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def relocateRows := connect (Query.transfer 4 3) (connect (Query.transfer 3 0)
  (connect (Query.transfer 5 3) (connect (Query.transfer 3 1)
  (connect (Query.transfer 6 3) (Query.transfer 3 2)))))
def shiftTime (a b c : Nat) :=
  2*a+1+(2*a+1+(2*b+1+(2*b+1+(2*c+1+(2*c+1)))))
theorem movePair {i j : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F) (a : Bits) :
    Runs (Query.transfer i j) (F a []) (2*a.length+1) (F [] (rev a [])) :=
  transferRun _ h.left h.right _ _

theorem shiftOk (a b c : Bits) (r : Bank) :
    Runs relocateRows ([]::[]::[]::[]::a::b::c::r) (shiftTime a.length b.length c.length)
      (a::b::c::[]::[]::[]::[]::r) := by
  have h43 := movePair (i:=4) (j:=3) (F:=fun U V => []::[]::[]::V::U::b::c::r) ⟨fun V => ⟨[[],[],[],V],b::c::r,rfl,fun _ => rfl⟩,fun U => ⟨[[],[],[]],U::b::c::r,rfl,fun _ => rfl⟩⟩ a
  have h30 := movePair (i:=3) (j:=0) (F:=fun U V => V::[]::[]::U::[]::b::c::r) ⟨fun V => ⟨[V,[],[]],[]::b::c::r,rfl,fun _ => rfl⟩,fun U => ⟨[],[]::[]::U::[]::b::c::r,rfl,fun _ => rfl⟩⟩ (rev a [])
  rw [revLen,List.length_nil,Nat.add_zero,undo] at h30
  have h53 := movePair (i:=5) (j:=3) (F:=fun U V => a::[]::[]::V::[]::U::c::r) ⟨fun V => ⟨[a,[],[],V,[]],c::r,rfl,fun _ => rfl⟩,fun U => ⟨[a,[],[]],[]::U::c::r,rfl,fun _ => rfl⟩⟩ b
  have h31 := movePair (i:=3) (j:=1) (F:=fun U V => a::V::[]::U::[]::[]::c::r) ⟨fun V => ⟨[a,V,[]],[]::[]::c::r,rfl,fun _ => rfl⟩,fun U => ⟨[a],[]::U::[]::[]::c::r,rfl,fun _ => rfl⟩⟩ (rev b [])
  rw [revLen,List.length_nil,Nat.add_zero,undo] at h31
  have h63 := movePair (i:=6) (j:=3) (F:=fun U V => a::b::[]::V::[]::[]::U::r) ⟨fun V => ⟨[a,b,[],V,[],[]],r,rfl,fun _ => rfl⟩,fun U => ⟨[a,b,[]],[]::[]::U::r,rfl,fun _ => rfl⟩⟩ c
  have h32 := movePair (i:=3) (j:=2) (F:=fun U V => a::b::V::U::[]::[]::[]::r) ⟨fun V => ⟨[a,b,V],[]::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[a,b],U::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (rev c [])
  rw [revLen,List.length_nil,Nat.add_zero,undo] at h32
  exact h43.thenRun (h30.thenRun (h53.thenRun (h31.thenRun (h63.thenRun h32))))
#print axioms movePair
#print axioms shiftOk
end SatReview.Gen.Hist.VM.Forge
