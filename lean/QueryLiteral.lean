import QueryGenerate
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def raw (a : Bits) (h k : Nat) (b y : Bits) (r : Bank) : Bank :=
  a::tally h::tally k::b::[]::[]::y::[]::r

-- Read one index and polarity. The first push opens the literal.
def emitLit : Listing :=
  [.put 6 true 1,.take 0 3 2 3,.put 6 true 1,.put 6 false 4,
   .take 0 5 5 6,.put 6 false 7,.put 6 true 7]

variable (h k : Nat) (b : Bits) (r : Bank)

theorem indexRun (i : Nat) (v : Bool) (a y : Bits) :
    Route emitLit ⟨1,raw (field i v a) h k b y r⟩ (2*i+1)
      ⟨3,raw (v::a) h k b (marksOut i y) r⟩ := by
  have e : At emitLit 1 (.take 0 3 2 3) := rfl
  induction i generalizing y with
  | zero => exact take0 e (true::v::a) _
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*i),Nat.add_assoc]
    exact ((take0 e (false::field i v a) (tally h::tally k::b::[]::[]::y::[]::r)).join
      (push6 (show At emitLit 2 (.put 6 true 1) from rfl) _ _ _ _ _ _ _ _)).join (ih (true::y))

theorem literalRun (i : Nat) (v : Bool) (a y : Bits) :
    Runs emitLit (raw (field i v a) h k b y r) (1+(2*i+1)+1+1+1)
      (raw a h k b (litOut i v y) r) := by
  have w := (push6 (show At emitLit 0 (.put 6 true 1) from rfl)
    (field i v a) (tally h) (tally k) b [] [] y ([]::r)).join (indexRun h k b r i v a (true::y))
  have u := (w.join (push6 (show At emitLit 3 (.put 6 false 4) from rfl)
    (v::a) _ _ _ _ _ _ _)).join (take0 (show At emitLit 4 (.take 0 5 5 6) from rfl) (v::a) _)
  cases v with
  | false => exact u.join (push6 (show At emitLit 5 (.put 6 false 7) from rfl) _ _ _ _ _ _ _ _)
  | true => exact u.join (push6 (show At emitLit 6 (.put 6 true 7) from rfl) _ _ _ _ _ _ _ _)
#print axioms indexRun
#print axioms literalRun
end SatReview.Gen.Hist.VM.Query
