import GuardedSense
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def readCode := Start.twin 2 4 ;; fetch 4 3 ;; wipe 4 ;; put 7 true
def read : Piece := ⟨readCode.code,Forge.price readCode⟩
def start (y t u : Bits) (r : Bank) := Guarded.slot y t [] ([]::[]::[]::u::r)
theorem readOk (y x z u : Bits) (r : Bank) :
    Executes Guarded.read (Guarded.start y (packetWord x z) u r)
      (Guarded.slot y (packetWord x z) x ([]::[]::[]::(true::u)::r)) := by
  let t := packetWord x z
  let a := Guarded.start y t u r
  let d := Flow.mass a
  have lt : t.length ≤ d := Flow.field (x:=a) (.tail _ (.tail _ (.head _)))
  have lx := (Matrix.divide x z lt).left
  have lz := (Matrix.divide x z lt).right
  apply Flow.charge (p:=readCode)
  have h0 := twinOk (i:=1) (j:=3) (F:=fun U V => y::U::[]::V::[]::[]::u::r)
    ⟨fun V => ⟨[y],[]::V::[]::[]::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,U,[]],[]::[]::u::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (lt)
  have h1 := fetchAt (i:=4) (j:=3) (F:=fun U V => []::y::t::V::U::[]::[]::u::r)
    ⟨fun V => ⟨[[],y,t,V],[]::[]::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,t],U::[]::[]::u::r,rfl,fun _ => rfl⟩⟩ (x) (z) (lx)
  have h2 := clearAt [[],y,t,x] (z) ([]::[]::u::r) (lz)
  have h3 := write d [[],y,t,x,[],[],[]] (u) (r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms readOk
end SatReview.Gen.Hist.VM.Guarded
