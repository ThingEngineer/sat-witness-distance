import StartAllocate
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def constCode := simple 1 false true ;; twin 1 4 ;; advance 1 ;; simple 1 false true ;; twin 1 5 ;; twin 1 2 ;; advance 1

theorem constOk {d e : Nat} (hn : K (e+3) ≤ d) (g b s : Bits) (r : Bank) :
    Good d constCode (g::valKey (e+1)::[]::[]::[]::[]::[]::[]::[]::[]::b::s::r)
      (pushGate (.alloc (plain (e+2))) (pushGate (.alloc (plain (e+1))) g)::valKey (e+3)::valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r) := by
  have hz := keyShort (earlier (earlier hn))
  have ho := keyShort (earlier hn)
  let a := pushGate (.alloc (plain (e+1))) g
  let t := pushGate (.alloc (plain (e+2))) a
  have h0 := simpleOk (i:=1) (r:=valKey (e+1)::[]::[]::[]::[]::[]::[]::[]::[]::b::s::r) (plain (e+1)) (g) false
    ⟨[],[]::[]::[]::[]::[]::[]::[]::[]::b::s::r,rfl,rfl⟩ (hz)
  have h1 := twinOk (i:=0) (j:=3) (F:=fun U V => U::[]::[]::V::[]::[]::[]::[]::[]::b::s::r)
    ⟨fun V => ⟨[],[]::[]::V::[]::[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[]],[]::[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩⟩
    (valKey (e+1)) (a) (hz)
  have h2 := advanceOk (i:=e+1) (earlier hn) [a] ([]::[]::valKey (e+1)::[]::[]::[]::[]::[]::b::s::r)
  have h3 := simpleOk (i:=1) (r:=valKey (e+2)::[]::[]::valKey (e+1)::[]::[]::[]::[]::[]::b::s::r) (plain (e+2)) (a) false
    ⟨[],[]::[]::valKey (e+1)::[]::[]::[]::[]::[]::b::s::r,rfl,rfl⟩ (ho)
  have h4 := twinOk (i:=0) (j:=4) (F:=fun U V => U::[]::[]::valKey (e+1)::V::[]::[]::[]::[]::b::s::r)
    ⟨fun V => ⟨[],[]::[]::valKey (e+1)::V::[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[],valKey (e+1)],[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩⟩
    (valKey (e+2)) (t) (ho)
  have h5 := twinOk (i:=0) (j:=1) (F:=fun U V => U::V::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r)
    ⟨fun V => ⟨[],V::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r,rfl,fun _ => rfl⟩⟩
    (valKey (e+2)) (t) (ho)
  have h6 := advanceOk (i:=e+2) (hn) [t] (valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms constOk
end SatReview.Gen.Hist.VM.Start
