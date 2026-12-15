import LaunchLoop
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def seedCode := put 12 false ;; put 12 false ;; each 7 (pair 12) ;; put 12 true ;; put 12 true
def seed : Piece := ⟨seedCode.code,Forge.price seedCode⟩
theorem seedOk (x y b j : Bits) (n : Nat) (a c e k : Bits) (r : Bank) :
    Executes seed (x::y::b::j::[]::[]::[]::Roster.ticks n::a::c::e::k::[]::r)
      (x::y::b::j::[]::[]::[]::[]::a::c::e::k::putNumber (2^n) [false]::r) := by
  let u := [x,y,b,j,[],[],[]]
  let v := [x,y,b,j,[],[],[],Roster.ticks n,a,c,e,k]
  let w : Bank := [x,y,b,j,[],[],[],[],a,c,e,k]
  let z := row u n a c e k [] r
  let d := Flow.mass z
  have h := Character.marks (k:=n) (Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have f := Forge.Walk.exit u [] (a::c::e::k::body n::r) (spin d u n a c e k r) h
  rw [encode]
  apply Flow.charge (p:=seedCode)
  exact (Forge.write d v [] r false).next ((Forge.write d v [false] r false).next
    (f.next ((Forge.write d w (body n) r true).next (Forge.write d w (true::body n) r true))))
#print axioms seedOk
end SatReview.Gen.Hist.VM.Launch
