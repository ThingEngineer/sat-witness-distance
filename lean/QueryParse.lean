import SchedulePadding
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Parse the current source packet. The unary declaration is authoritative.
def scanNat : Bits → Option (Nat × Bits)
  | [] => none
  | false::t => some (0,t)
  | true::t => match scanNat t with
    | some (j,b) => some (j+1,b)
    | none => none

theorem scanNatPut (i : Nat) (t : Bits) : scanNat (unary i t) = some (i,t) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [unary,scanNat,ih]

def scanLit (n : Nat) (b : Bits) : Option (Lit n × Bits) :=
  match scanNat b with
  | some (i,v::z) => if h : i < n then some (⟨⟨i,h⟩,v⟩,z) else none
  | _ => none

theorem scanLitPut {n : Nat} (l : Lit n) (t : Bits) :
    scanLit n (putLit l t) = some (l,t) := by
  cases l with
  | mk i v =>
    rw [putLit,scanLit,scanNatPut]
    dsimp only
    rw [dif_pos i.isLt]

def scanList {α : Type} (get : Bits → Option (α × Bits)) :
    Nat → Bits → Option (List α × Bits)
  | _,[] => none
  | _,false::t => some ([],t)
  | 0,true::_ => none
  | k+1,true::t => match get t with
    | none => none
    | some (x,z) => match scanList get k z with
      | none => none
      | some (xs,w) => some (x::xs,w)
#print axioms scanNatPut
#print axioms scanLitPut
end SatReview.Gen.Hist.VM.Query
