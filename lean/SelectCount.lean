import SelectReader
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def items (p : Phase) (x : Bits) := (count p x).fst+(count p x).snd

theorem itemsStep (p : Phase) (v : Bool) (x : Bits) :
    items p (v::x) = (nv p v+nc p v)+items (next p v) x := by
  have a (u w i j : Nat) : u+i+(w+j) = i+j+(u+w) := by
    rw [Nat.add_comm u i,Nat.add_comm w j,Nat.add_assoc,Nat.add_left_comm u j,Nat.add_assoc]
  exact a _ _ _ _

theorem itemsBound (p : Phase) (x : Bits) : items p x ≤ x.length := by
  induction x generalizing p with
  | nil => exact Nat.le_refl _
  | cons v x ih =>
    have e : nv p v+nc p v ≤ 1 := by cases p <;> cases v <;> decide
    rw [itemsStep,Nat.add_comm]
    exact Nat.add_le_add (ih _) e

theorem scanWalk (h : Head) (x y : Bits) (s n : Nat) (r : Bank) (p : Phase) :
    Route scan ⟨pc p,readBank h x y s n r⟩ (4*x.length+1)
      ⟨21,readBank h [] (rev x y) (s+items p x) (n+(count p x).fst) r⟩ := by
  induction x generalizing y s n p with
  | nil => exact take1 (readTag p) _ [] _
  | cons v x ih =>
    have e : (count p (v::x)).fst = nv p v+(count (next p v) x).fst :=
      Nat.add_comm _ _
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (4*x.length),Nat.add_assoc,
      itemsStep,e,← Nat.add_assoc s,← Nat.add_assoc n]
    exact (scanOne h x y s n r p v).join (ih _ _ _ _)

theorem scanBack (h : Head) (x y : Bits) (s n : Nat) (r : Bank) :
    Route scan ⟨21,readBank h x y s n r⟩ (2*y.length+1)
      ⟨24,readBank h (rev y x) [] s n r⟩ := by
  have l : At scan 21 (.take 4 24 22 23) := rfl
  induction y generalizing x with
  | nil => exact pull4 l _ _ _ _ [] _
  | cons b y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := pull4 l h.x x h.tape h.level (b::y) ([]::[]::[]::tally s::[]::tally n::r)
    cases b with
    | false => exact (a.join (put1 (show At scan 22 (.put 1 false 21) from rfl) _ _ _)).join (ih (false::x))
    | true => exact (a.join (put1 (show At scan 23 (.put 1 true 21) from rfl) _ _ _)).join (ih (true::x))

def parser := connect (loadBits 8 [false,false]) scan
def parseTime (s : Nat) := 2+(4*s+1+(2*s+1))

theorem parseRun (h : Head) (r : Bank) :
    let z := counts h.y
    Runs parser (work h [] [] 0 0 ([]::r)) (parseTime h.y.length)
      (work h [] [] (z.fst+2+z.snd) 0 (tally z.fst::r)) := by
  have a := loadRun (pre8 h [] []) ([]::[]::r) [false,false]
  have b := scanWalk h h.y [] 2 0 r Phase.head
  have c := scanBack h [] (rev h.y []) (2+items Phase.head h.y) (0+(counts h.y).fst) r
  rw [revLen,List.length_nil,Nat.add_zero,undo] at c
  have d := b.join c
  have e : 2+items Phase.head h.y = (counts h.y).fst+2+(counts h.y).snd := by
    rw [Nat.add_comm (counts h.y).fst 2,Nat.add_assoc]
    rfl
  rw [e,Nat.zero_add] at d
  exact a.thenRun d
#print axioms itemsStep
#print axioms itemsBound
#print axioms scanWalk
#print axioms scanBack
#print axioms parseRun
end SatReview.Gen.Hist.VM.Selector
