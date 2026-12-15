import SelectCompare
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def measureCode : Listing :=
  [.take 8 1 0 0, .take 4 3 2 2, .put 8 false 1]
def clearCode : Listing :=
  [.take 4 1 0 0, .take 9 2 1 1]

def pre8 (h : Head) (a b : Bits) : Bank := [h.x,h.y,h.tape,h.level,a,b,[],[]]

theorem discardScale (h : Head) (a : Bits) (s : Nat) (r : Bank) :
    Route measureCode ⟨0,work h a [] s 0 r⟩ (s+1) ⟨1,work h a [] 0 0 r⟩ := by
  have l : At measureCode 0 (.take 8 1 0 0) := rfl
  induction s with
  | zero => exact Route.one (Step.take (pre8 h a []) [] ([]::r) l)
  | succ s ih =>
    rw [Nat.add_comm (Nat.succ s)]
    exact (Route.one (Step.take (pre8 h a []) (tally (s+1)) ([]::r) l)).join ih

theorem measure (h : Head) (a : Bits) (k : Nat) (r : Bank) :
    Route measureCode ⟨1,work h a [] k 0 r⟩ (2*a.length+1) ⟨3,work h [] [] (a.length+k) 0 r⟩ := by
  have l : At measureCode 1 (.take 4 3 2 2) := rfl
  induction a generalizing k with
  | nil =>
    rw [List.length_nil,Nat.zero_add k]
    exact pull4 l _ _ _ _ [] _
  | cons x a ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*a.length),Nat.add_assoc,Nat.succ_add a.length k]
    have t := pull4 l h.x h.y h.tape h.level (x::a) ([]::[]::[]::tally k::[]::r)
    have z := Route.one (Step.put (pre8 h a []) (tally k) ([]::r)
      (show At measureCode 2 (.put 8 false 1) from rfl))
    cases x <;> exact (t.join z).join (ih (k+1))

theorem dropFactor (h : Head) (a b : Bits) (w : Nat) (r : Bank) :
    Route clearCode ⟨0,work h a b 0 w r⟩ (a.length+1) ⟨1,work h [] b 0 w r⟩ := by
  have l : At clearCode 0 (.take 4 1 0 0) := rfl
  induction a with
  | nil => exact pull4 l _ _ _ _ [] _
  | cons x a ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ a.length)]
    have t := pull4 l h.x h.y h.tape h.level (x::a) (b::[]::[]::[]::tally w::r)
    cases x <;> exact t.join ih

theorem dropWidth (h : Head) (b : Bits) (w : Nat) (r : Bank) :
    Route clearCode ⟨1,work h [] b 0 w r⟩ (w+1) ⟨2,work h [] b 0 0 r⟩ := by
  have l : At clearCode 1 (.take 9 2 1 1) := rfl
  induction w with
  | zero => exact Route.one (Step.take [h.x,h.y,h.tape,h.level,[],b,[],[],[]] [] r l)
  | succ w ih =>
    rw [Nat.add_comm (Nat.succ w)]
    exact (Route.one (Step.take [h.x,h.y,h.tape,h.level,[],b,[],[],[]] (tally (w+1)) r l)).join ih
#print axioms discardScale
#print axioms measure
#print axioms dropFactor
#print axioms dropWidth
end SatReview.Gen.Hist.VM.Selector
