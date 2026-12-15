import CandidateBridge
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fee := together (together (Budget.fixed 1) (lin 16 7)) (Budget.fixed 1)
def raw : Piece := ⟨Candidate.code,fee.clock⟩
def call := Active.under 4 Candidate.raw
def init (w y : Bits) (r : Bank) := w::y::[]::[]::[]::[]::r
theorem check (w y : Bits) (r : Bank) :
    ∃ a b c d e : Bits, Executes call (Candidate.init w y r)
      (a::b::c::d::e::[Direct.test y w]::r) := by
  match Direct.verdict y w with
  | ⟨p,a,b,c,d,e,t,h⟩ =>
    have u := Route.one (Step.take [w,y] [] ([]::[]::[]::r)
      (show At Candidate.code 0 (.take 2 12 12 12) from rfl))
    have v := framedRoute ([]::r) t
    have z := Route.one (Step.put [a,b,c,d,e] [] r (checkerAt h))
    let k := Candidate.init w y r
    have l : y.length ≤ (VM.pack k).length := Bypass.component (r:=k) (.tail _ (.head _))
    have g := Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left 16 l) 7) 1) 1
    have f : Active.RunsOn Candidate.raw k (a::b::c::d::e::[Direct.test y w]::r) :=
      ((u.join v).join z).weaken (Nat.le_trans g (fee.covers _))
    exact ⟨a,b,c,d,e,(runSafe [[],[],[],[]] f).grow
      (monotoneClock fee.clock (packedTail [[],[],[],[]] k))⟩
#print axioms check
end SatReview.Gen.Hist.VM.Candidate
