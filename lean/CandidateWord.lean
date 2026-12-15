import CandidatePad
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fill := put 2 false ;; each 3 step ;; fetch 2 0
def pad : Piece := ⟨fill.code,Forge.price fill⟩
theorem padded {n i : Nat} (h : i < 2^n) (r : Bank) :
    Executes Candidate.pad ([]::Forge.binary i::[]::Roster.ticks n::r)
      (Direct.word n i::[]::[]::[]::r) := by
  let x := Forge.binary i
  let a := []::x::[]::Roster.ticks n::r
  let d := Flow.mass a
  have l := Character.marks (k:=n) (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.head _)))))
  have f := Forge.write d [[],x] [] (Roster.ticks n::r) false
  have g := padWalk d n (Forge.binary i) [] r (bitsBound h _)
  rw [binValue] at g
  let w := Direct.word n i
  have u := Forge.Walk.exit [[],[],packetWord w []] [] r g l
  have s := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::r)
    ⟨fun V => ⟨[V,[]],[]::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[],[]::U::[]::r,rfl,fun _ => rfl⟩⟩ w [] (Nat.le_trans (Nat.le_of_eq (serializeLength _ _)) l)
  exact Flow.charge (f.next (u.next s))
def verify := Flow.join call Clean
theorem verifierOk (w y : Bits) (r : Bank) :
    Executes Candidate.verify (Candidate.init w y r)
      ([]::[]::[]::[]::[]::[Direct.test y w]::r) := by
  match Candidate.check w y r with
  | ⟨a,b,c,d,e,u⟩ => exact Flow.link u (CleanOk a b c d e _ r)
#print axioms padded
#print axioms verifierOk
end SatReview.Gen.Hist.VM.Candidate
