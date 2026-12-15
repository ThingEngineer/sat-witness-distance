import RestrictPrepare
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def WriteCode (v : Bool) := wipe 9 ;; put 14 v ;; put 15 false ;; put 15 v ;; spill 13 0 ;; fetch 0 15 ;; put 15 true ;; put 15 true
def Write (v : Bool) : Flow.Piece := ⟨(WriteCode v).code,Forge.price (WriteCode v)⟩
def WriteInput (b w x n j a s k : Bits) (r : Bank) :=
  []::[]::b::[]::w::[]::[]::[]::[]::x::[]::[]::n::j::a::s::k::r
theorem WriteOk (v : Bool) (b w x n j a s k : Bits) (r : Bank) :
    Executes (Write v) (WriteInput b w x n j a s k r)
      ([]::[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::j::(v::a)::(true::(true::(j++(v::(false::s)))))::k::r) := by
  let bank0 := WriteInput b w x n j a s k r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=WriteCode v)
  have h0 := clearAt [[],[],b,[],w,[],[],[],[]] (x) ([]::[]::n::j::a::s::k::r) (lenx)
  have h1 := write d [[],[],b,[],w,[],[],[],[],[],[],[],n,j] (a) (s::k::r) v
  have h2 := write d [[],[],b,[],w,[],[],[],[],[],[],[],n,j,(v::a)] (s) (k::r) false
  have h3 := write d [[],[],b,[],w,[],[],[],[],[],[],[],n,j,(v::a)] ((false::s)) (k::r) v
  have h4 := saveAt (i:=13) (j:=0) (F:=fun U V => V::[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::U::(v::a)::(v::(false::s))::k::r)
    ⟨fun V => ⟨[V,[],b,[],w,[],[],[],[],[],[],[],n],(v::a)::(v::(false::s))::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::U::(v::a)::(v::(false::s))::k::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h5 := prependAt (i:=0) (j:=15) (F:=fun U V => U::[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::j::(v::a)::V::k::r)
    ⟨fun V => ⟨[],[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::j::(v::a)::V::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],b,[],w,[],[],[],[],[],[],[],n,j,(v::a)],k::r,rfl,fun _ => rfl⟩⟩ (j) [] ((v::(false::s))) (lenj)
  have h6 := write d [[],[],b,[],w,[],[],[],[],[],[],[],n,j,(v::a)] ((j++(v::(false::s)))) (k::r) true
  have h7 := write d [[],[],b,[],w,[],[],[],[],[],[],[],n,j,(v::a)] ((true::(j++(v::(false::s))))) (k::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms WriteOk
end SatReview.Gen.Hist.VM.Restrict
