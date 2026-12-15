import RestrictAttach
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PrepareCode := Start.twin 15 9 ;; put 9 false ;; put 9 true ;; spill 13 0 ;; fetch 0 9 ;; put 9 true ;; put 9 true ;; spill 12 0 ;; fetch 0 9 ;; put 10 false ;; Start.twin 16 11
def Prepare : Flow.Piece := ⟨PrepareCode.code,Forge.price PrepareCode⟩
def PrepareInput (b w n j a s k : Bits) (r : Bank) :=
  []::[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::n::j::a::s::k::r
theorem PrepareOk (b w n j a s k : Bits) (r : Bank) :
    Executes Prepare (PrepareInput b w n j a s k r)
      ([]::[]::b::[]::w::[]::[]::[]::[]::(n++(true::(true::(j++(true::(false::s))))))::(false::[])::k::n::j::a::s::k::r) := by
  let bank0 := PrepareInput b w n j a s k r
  let d := Flow.mass bank0
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PrepareCode)
  have h0 := twinOk (i:=14) (j:=8) (F:=fun U V => []::b::[]::w::[]::[]::[]::[]::V::[]::[]::n::j::a::U::k::r)
    ⟨fun V => ⟨[[],b,[],w,[],[],[],[],V,[],[],n,j,a],k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],b,[],w,[],[],[],[]],[]::[]::n::j::a::U::k::r,rfl,fun _ => rfl⟩⟩
    (s) ([]) (lens)
  have h1 := write d [[],[],b,[],w,[],[],[],[]] (s) ([]::[]::n::j::a::s::k::r) false
  have h2 := write d [[],[],b,[],w,[],[],[],[]] ((false::s)) ([]::[]::n::j::a::s::k::r) true
  have h3 := saveAt (i:=13) (j:=0) (F:=fun U V => V::[]::b::[]::w::[]::[]::[]::[]::(true::(false::s))::[]::[]::n::U::a::s::k::r)
    ⟨fun V => ⟨[V,[],b,[],w,[],[],[],[],(true::(false::s)),[],[],n],a::s::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::b::[]::w::[]::[]::[]::[]::(true::(false::s))::[]::[]::n::U::a::s::k::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h4 := prependAt (i:=0) (j:=9) (F:=fun U V => U::[]::b::[]::w::[]::[]::[]::[]::V::[]::[]::n::j::a::s::k::r)
    ⟨fun V => ⟨[],[]::b::[]::w::[]::[]::[]::[]::V::[]::[]::n::j::a::s::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],b,[],w,[],[],[],[]],[]::[]::n::j::a::s::k::r,rfl,fun _ => rfl⟩⟩ (j) [] ((true::(false::s))) (lenj)
  have h5 := write d [[],[],b,[],w,[],[],[],[]] ((j++(true::(false::s)))) ([]::[]::n::j::a::s::k::r) true
  have h6 := write d [[],[],b,[],w,[],[],[],[]] ((true::(j++(true::(false::s))))) ([]::[]::n::j::a::s::k::r) true
  have h7 := saveAt (i:=12) (j:=0) (F:=fun U V => V::[]::b::[]::w::[]::[]::[]::[]::(true::(true::(j++(true::(false::s)))))::[]::[]::U::j::a::s::k::r)
    ⟨fun V => ⟨[V,[],b,[],w,[],[],[],[],(true::(true::(j++(true::(false::s))))),[],[]],j::a::s::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::b::[]::w::[]::[]::[]::[]::(true::(true::(j++(true::(false::s)))))::[]::[]::U::j::a::s::k::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h8 := prependAt (i:=0) (j:=9) (F:=fun U V => U::[]::b::[]::w::[]::[]::[]::[]::V::[]::[]::n::j::a::s::k::r)
    ⟨fun V => ⟨[],[]::b::[]::w::[]::[]::[]::[]::V::[]::[]::n::j::a::s::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],b,[],w,[],[],[],[]],[]::[]::n::j::a::s::k::r,rfl,fun _ => rfl⟩⟩ (n) [] ((true::(true::(j++(true::(false::s)))))) (lenn)
  have h9 := write d [[],[],b,[],w,[],[],[],[],(n++(true::(true::(j++(true::(false::s))))))] ([]) ([]::n::j::a::s::k::r) false
  have h10 := twinOk (i:=15) (j:=10) (F:=fun U V => []::b::[]::w::[]::[]::[]::[]::(n++(true::(true::(j++(true::(false::s))))))::(false::[])::V::n::j::a::s::U::r)
    ⟨fun V => ⟨[[],b,[],w,[],[],[],[],(n++(true::(true::(j++(true::(false::s)))))),(false::[]),V,n,j,a,s],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],b,[],w,[],[],[],[],(n++(true::(true::(j++(true::(false::s)))))),(false::[])],n::j::a::s::U::r,rfl,fun _ => rfl⟩⟩
    (k) ([]) (lenk)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10))))))))))
#print axioms PrepareOk
end SatReview.Gen.Hist.VM.Restrict
