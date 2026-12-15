import PeriodRoom
namespace SatReview.Gen.Hist.Walsh
open Names
variable {e : Nat}

-- Search all ranks of the original formula. There are no maps, tables or queries.
def direct (g : CNF (e+1)) := extract (input g 0 (2^(e+1)) [] []) g

theorem directSound (g : CNF (e+1)) (v : Word (e+1)) (h : direct g = some v) : Sat g v := by
  unfold direct extract input at h
  dsimp only at h
  cases eq : scan g 0 [] (2^(e+1)) with
  | none => rw [eq] at h; cases h
  | some j =>
    rw [eq] at h
    cases h
    exact (scanSound _ _ _ _ _ eq).right

theorem directComplete (g : CNF (e+1)) (h : Has g) : ∃ v, direct g = some v := by
  cases h with
  | intro w hw =>
    let base := input g 0 (2^(e+1)) [] []
    have a := (codeSat base g w).mp hw
    have b : code base w < 2^(e+1) := rankBound _ _
    cases scanComplete g 0 [] (2^(e+1)) ⟨_,b,a⟩ with
    | intro j hj =>
      unfold direct extract input
      dsimp only
      rw [hj]
      exact ⟨_,rfl⟩

theorem directSuccess (g : CNF (e+1)) (h : Has g) :
    AtLeast 15 16 0 (fun _ => ∃ v, direct g = some v) :=
  ⟨1,Or.inl ⟨directComplete g h,rfl⟩,by decide⟩
#print axioms directSound
#print axioms directComplete
#print axioms directSuccess
end SatReview.Gen.Hist.Walsh
