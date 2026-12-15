import RestoreRankExact
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def front : Listing := [.take 2 12 12 12]
def bridge : Ins → Ins
  | .halt b => .put 5 b 43
  | op => relocate 1 op
def code := front ++ satCode.map bridge
theorem size : code.length = 43 := rfl
theorem mapped {Q : Listing} {i : Nat} {op : Ins} (h : At Q i op) :
    At (Q.map bridge) i (bridge op) := by
  induction Q generalizing i with
  | nil => cases i <;> cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : some x = some op := h
      cases e
      rfl
    | succ j => exact ih h

theorem checkerAt {i : Nat} {op : Ins} (h : At satCode i op) :
    At code (1+i) (bridge op) :=
  (placedParts (a:=front) (b:=satCode.map bridge) (placed code)).right i _ (mapped h)
def framed (r : Bank) (s : Config) : Config := ⟨1+s.pc,s.data++r⟩

theorem framedStep (r : Bank) {s u : Config} (h : Step satCode s u) :
    Step Candidate.code (framed r s) (framed r u) := by
  cases h with
  | put xs x ys e =>
    unfold framed
    dsimp only
    rw [catLaw,catLaw]
    exact Step.put xs x (ys++r) (checkerAt e)
  | take xs x ys e =>
    unfold framed
    dsimp only
    rw [catLaw,catLaw]
    cases x with
    | nil => exact Step.take xs [] (ys++r) (checkerAt e)
    | cons v x => cases v <;> exact Step.take xs (_::x) (ys++r) (checkerAt e)

theorem framedRoute (r : Bank) {s u : Config} {n : Nat} (h : Route satCode s n u) :
    Route Candidate.code (framed r s) n (framed r u) := by
  induction h with
  | stay => exact Route.stay _
  | one a => exact Route.one (framedStep r a)
  | join _ _ l k => exact l.join k
  | weaken _ l i => exact i.weaken l


#print axioms size
#print axioms mapped
#print axioms checkerAt
#print axioms framedStep
#print axioms framedRoute
end SatReview.Gen.Hist.VM.Candidate
