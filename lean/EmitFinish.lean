import EmitTape
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def gateLoop := each 0 stepCode
theorem gateOk {d : Nat} (xs : Gates) (h : (tape xs [false]).length ≤ d)
    (tail : Bus) (r : Bank) :
    Good d gateLoop (ready (tape xs [false]) [false] (ownerBits tail) r)
      (ready [] (Forge.signs (expand xs)) (ownerBits (Gen.slots (expand xs) tail)) r) := by
  let a := Forge.signs (expand xs)
  let e := ownerBits (Gen.slots (expand xs) tail)
  have k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (tapeLower xs [false]) h)
  exact Forge.Walk.exit [] [] ([]::[]::[]::a::[]::[]::[]::[]::[]::[]::e::[]::[]::r)
    (allGates xs [false] h tail r) k

def outKey (x : Aux) := digitsOf (liftA x)
def outputBits : Signals → Bits → Bits
  | [],t => false::t
  | x::xs,t => token (outKey x) (outputBits xs t)

def pending : Signals → Bits → Bits
  | [],t => t
  | x::xs,t => pending xs (token (outKey x) t)

def Small (xs : Signals) (d : Nat) := ∀ x, x ∈ xs → (outKey x).length ≤ d

theorem outputLen (x : Aux) (xs : Signals) (t : Bits) :
    (outputBits (x::xs) t).length = 2*(outKey x).length+1+(outputBits xs t).length+1 := by
  rw [outputBits,token,List.length_cons,packetLen]

theorem outputBounds (xs : Signals) (t : Bits) :
    let d := (outputBits xs t).length
    xs.length ≤ d ∧ t.length ≤ d ∧ Small xs d := by
  induction xs with
  | nil =>
    exact ⟨Nat.zero_le _,Nat.le_succ _,fun _ p => by cases p⟩
  | cons x xs ih =>
    dsimp only
    rw [outputLen,List.length_cons]
    have l := Nat.le_add_left (outputBits xs t).length (2*(outKey x).length+1)
    have k := Nat.le_trans l (Nat.le_succ _)
    refine ⟨Nat.succ_le_succ (Nat.le_trans ih.left l),Nat.le_trans ih.right.left k,?_⟩
    intro y p
    cases p with
    | head =>
      exact Nat.le_trans (fieldContains (liftA x))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    | tail _ p => exact Nat.le_trans (ih.right.right y p) k
#print axioms gateOk
#print axioms outputLen
#print axioms outputBounds
end SatReview.Gen.Hist.VM.Emit
