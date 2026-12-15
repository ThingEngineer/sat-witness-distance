import SurveyConvert
namespace SatReview.Gen.Hist.VM.Survey
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FileCode := wipe 8 ;; wipe 10 ;; spill 7 3 ;; wipe 7 ;; fetch 3 15 ;; spill 9 3 ;; wipe 9 ;; fetch 3 4
def File : Flow.Piece := ⟨FileCode.code,Forge.price FileCode⟩
def FileInput (y u j z w n : Bits) (r : Bank) :=
  []::y::u::[]::[]::[]::[]::j::z::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem FileOk (y u j z w n : Bits) (r : Bank) :
    Executes File (FileInput y u j z w n r)
      ([]::y::u::[]::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := FileInput y u j z w n r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FileCode)
  have h0 := clearAt [[],y,u,[],[],[],[],j] (z) (w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenz)
  have h1 := clearAt [[],y,u,[],[],[],[],j,[],w] (n) ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenn)
  have h2 := saveAt (i:=7) (j:=3) (F:=fun U V => []::y::u::V::[]::[]::[]::U::[]::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,u,V,[],[],[]],[]::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,u],[]::[]::[]::U::[]::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h3 := clearAt [[],y,u,packetWord (j) ([]),[],[],[]] (j) ([]::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenj)
  have h4 := fetchAt (i:=3) (j:=15) (F:=fun U V => []::y::u::U::[]::[]::[]::[]::[]::w::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,u],[]::[]::[]::[]::[]::w::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,u,U,[],[],[],[],[],w,[],[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h5 := saveAt (i:=9) (j:=3) (F:=fun U V => []::y::u::V::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,u,V,[],[],[],[],[]],[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,u],[]::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h6 := clearAt [[],y,u,packetWord (w) ([]),[],[],[],[],[]] (w) ([]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenw)
  have h7 := fetchAt (i:=3) (j:=4) (F:=fun U V => []::y::u::U::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,u],V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,u,U],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms FileOk
end SatReview.Gen.Hist.VM.Survey
