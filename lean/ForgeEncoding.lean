import ForgeWalk
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n : Nat}
def encClause : Clause n → Bits → Bits
  | [],t => t
  | a::c,t => encClause c (packetWord (signed a) t)

def front : CNF n → Bits
  | [] => [false]
  | a::g => true::encClause a (front g)

def back : CNF n → Bits → Bits
  | [],t => t
  | a::g,t => back g (true::encClause a t)

theorem backAppend (a b : CNF n) (t : Bits) :
    back (a++b) t = back b (back a t) := by
  induction a generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem restTriples {c : Clause n} {g : CNF n} (a : trueTriples (c::g)) :
    trueTriples g := fun v h => a v (List.Mem.tail _ h)
theorem shape {c : Clause n} {g : CNF n} (a : trueTriples (c::g)) :
    ∃ x y z, c = [x,y,z] := by
  cases a c (List.Mem.head _) with
  | intro x p => cases p with
    | intro y p => cases p with
      | intro z p => exact ⟨x,y,z,p.left⟩

theorem subsetLen (g : CNF n) : (keepLast g).length ≤ g.length := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons a g ih =>
    rw [keepLast,List.length_cons]
    dsimp only
    cases e : duplicateOf a (keepLast g) with
    | false => rw [if_neg (by decide : ¬ false = true)]; exact Nat.succ_le_succ ih
    | true => rw [if_pos rfl]; exact Nat.le_trans ih (Nat.le_succ _)
#print axioms backAppend
#print axioms restTriples
#print axioms shape
#print axioms subsetLen
end SatReview.Gen.Hist.VM.Forge
