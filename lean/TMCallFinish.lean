import TMCallRun
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def endPC (c : TapeTM.Table) := 28+33*c.length
def post (c : TapeTM.Table) : Listing :=
  [.take 0 (endPC c) 19 19,.take 0 21 20 20,
   .take 1 25 25 22,.take 1 25 23 24,.put 5 false 21,.put 5 true 21,
   .take 5 (endPC c) 26 27,.put 0 false 25,.put 0 true 25]
def returns : Ports := ⟨19,fun _ => 20⟩
def emit (c : TapeTM.Table) := TMCall.code c (post c) returns

variable (c : TapeTM.Table)
theorem endEq : (TMCall.emit c).length = endPC c := by
  unfold TMCall.emit TMCall.code Emulate.program
  rw [lenCat,lenCat,Emulate.tableSize,← Nat.add_assoc]
  rfl

theorem erase {p j : Nat} (h : At (TMCall.emit c) p (.take 0 j p p)) (b : Bits) (r : Bank) :
    Route (TMCall.emit c) ⟨p,b::r⟩ (b.length+1) ⟨j,[]::r⟩ := by
  induction b with
  | nil => exact take0 h _ _
  | cons v b ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ _) 1]
    cases v <;> exact (take0 h _ _).join ih

def buffer (x y z w u : Bits) : Bank := [[],x,y,z,w,u]
theorem restore (x y z w u a : Bits) :
    Route (TMCall.emit c) ⟨25,[a,x,y,z,w,u]⟩ (2*u.length+1)
      ⟨endPC c,[rev u a,x,y,z,w,[]]⟩ := by
  have l : At (TMCall.emit c) 25 (.take 5 (endPC c) 26 27) := rfl
  induction u generalizing a with
  | nil => exact pull5 l _ _ _ _ _ [] []
  | cons v u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*u.length),Nat.add_assoc]
    have t := pull5 l a x y z w (v::u) []
    cases v with
    | false => exact (t.join (put0 (show At (TMCall.emit c) 26 (.put 0 false 25) from rfl) _ _)).join (ih _)
    | true => exact (t.join (put0 (show At (TMCall.emit c) 27 (.put 0 true 25) from rfl) _ _)).join (ih _)
#print axioms endEq
#print axioms erase
#print axioms restore
end SatReview.Gen.Hist.VM.TMCall
