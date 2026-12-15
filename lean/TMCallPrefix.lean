import EmulateInterpreter
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def setup (j : Nat) : Listing := changeOrder ++
  [.take 1 15 13 14,.put 2 false 12,.put 2 true 12,
   .take 2 j 16 17,.put 1 false 18,.put 1 true 18,.put 1 true 15]

variable (j : Nat)
theorem reverse (x b y : Bits) (r : Bank) :
    Route (setup j) ⟨12,b::x::y::r⟩ (2*x.length+1) ⟨15,b::[]::rev x y::r⟩ := by
  have l : At (setup j) 12 (.take 1 15 13 14) := rfl
  induction x generalizing y with
  | nil => exact take1 l _ _ _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have f := take1 l b (v::x) (y::r)
    cases v with
    | false => exact (f.join (put2 (show At (setup j) 13 (.put 2 false 12) from rfl) _ _ _ _)).join (ih _)
    | true => exact (f.join (put2 (show At (setup j) 14 (.put 2 true 12) from rfl) _ _ _ _)).join (ih _)

def cells (x : Bits) := Emulate.bits (x.map some)
theorem build (x b y : Bits) (r : Bank) :
    Route (setup j) ⟨15,b::cells y::x::r⟩ (3*x.length+1) ⟨j,b::cells (rev x y)::[]::r⟩ := by
  have l : At (setup j) 15 (.take 2 j 16 17) := rfl
  induction x generalizing y with
  | nil => exact take2 l _ _ _ _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have f := take2 l b (cells y) (v::x) r
    have g : Route (setup j) ⟨15,b::cells y::(v::x)::r⟩ 2 ⟨18,b::(v::cells y)::x::r⟩ := by
      cases v with
      | false => exact f.join (put1 (show At (setup j) 16 (.put 1 false 18) from rfl) _ _ _)
      | true => exact f.join (put1 (show At (setup j) 17 (.put 1 true 18) from rfl) _ _ _)
    exact (g.join (put1 (show At (setup j) 18 (.put 1 true 15) from rfl) _ _ _)).join (ih (v::y))
#print axioms reverse
#print axioms build
end SatReview.Gen.Hist.VM.TMCall
