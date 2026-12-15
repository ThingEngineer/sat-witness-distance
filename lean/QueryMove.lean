import QueryHeader
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def transfer (i j : Nat) : Listing :=
  [.take i 3 1 2,.put j false 0,.put j true 0]

def empty (i : Nat) : Listing := [.take i 1 0 0]
theorem emptyRun (x : Bank) (b : Bits) (r : Bank) :
    Runs (empty x.length) (x++(b::r)) (b.length+1) (x++([]::r)) := by
  have a : At (empty x.length) 0 (.take x.length 1 0 0) := rfl
  induction b with
  | nil => exact Route.one (Step.take x [] r a)
  | cons v b ih =>
    rw [List.length_cons,Nat.add_comm (b.length+1) 1]
    cases v <;> exact (Route.one (Step.take x (_::b) r a)).join ih

def Port (i : Nat) (f : Bits → Bank) :=
  ∃ x r : Bank, x.length = i ∧ ∀ b, f b = x++(b::r)
theorem popPort {i p e z o : Nat} {f : Bits → Bank} {P : Listing}
    (a : At P p (.take i e z o)) (h : Port i f) (b : Bits) :
    Route P ⟨p,f b⟩ 1 ⟨popNext b e z o,f (b.drop 1)⟩ := by
  cases h with
  | intro x u => cases u with
    | intro r v =>
      rw [v.right,v.right]
      rw [← v.left] at a
      exact Route.one (Step.take x b r a)

theorem putPort {i p j : Nat} {f : Bits → Bank} {P : Listing} {v : Bool}
    (a : At P p (.put i v j)) (h : Port i f) (b : Bits) :
    Route P ⟨p,f b⟩ 1 ⟨j,f (v::b)⟩ := by
  cases h with
  | intro x u => cases u with
    | intro r t =>
      rw [t.right,t.right]
      rw [← t.left] at a
      exact Route.one (Step.put x b r a)
#print axioms emptyRun
#print axioms popPort
#print axioms putPort
end SatReview.Gen.Hist.VM.Query
