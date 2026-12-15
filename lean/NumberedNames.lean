import NumberedPair
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
def tag : Bool → Letter → Nat
  | false,none => 1
  | false,some false => 2
  | false,some true => 3
  | true,none => 4
  | true,some false => 5
  | true,some true => 6

def name : Key → Nat
  | .ctrl t i => pair t (pair i 0)
  | .cell t d i a => pair t (pair i (tag d a))

def fromTag (t i : Nat) : Nat → Key
  | 1 => .cell t false i none
  | 2 => .cell t false i (some false)
  | 3 => .cell t false i (some true)
  | 4 => .cell t true i none
  | 5 => .cell t true i (some false)
  | 6 => .cell t true i (some true)
  | _ => .ctrl t i

def decode (k : Nat) := fromTag (unpack k).fst (unpack (unpack k).snd).fst (unpack (unpack k).snd).snd

theorem leftInverse (x : Key) : decode (name x) = x := by
  cases x with
  | ctrl t i =>
    rw [name,decode,inverse]
    dsimp only
    rw [inverse]
    rfl
  | cell t d i a =>
    rw [name,decode,inverse]
    dsimp only
    rw [inverse]
    cases d <;> cases a with
    | none => rfl
    | some v => cases v <;> rfl

theorem injective {x y : Key} (e : name x = name y) : x = y :=
  (leftInverse x).symm.trans ((congrArg decode e).trans (leftInverse y))
#print axioms leftInverse
#print axioms injective
end SatReview.Gen.Hist.VM.Numbered
