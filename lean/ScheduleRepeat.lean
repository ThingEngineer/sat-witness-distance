import SchedulePlan
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- A saved unary count occupies register 7, terminated by a true bit.
-- The back edge reads empty register 6. Nested counts can share register 7.
def counter : Nat → Bits → Bits
  | 0,s => true::s
  | n+1,s => false::counter n s

def cycle (P : Listing) : Listing :=
  let z := 1+P.length+1
  [Ins.take 7 z 1 z] ++ (P.map (relocate 1) ++ [Ins.take 6 0 0 0])

def slot (h : Head) (a b s : Bits) (r : Bank) := regs h a b [] s r
def mem (h : Head) (a b : Nat) (s : Bits) (r : Bank) := slot h (tally a) (tally b) s r

theorem cycleEnd (P : Listing) (h : Head) (a b s : Bits) (r : Bank) :
    Runs (cycle P) (slot h a b (counter 0 s) r) 1 (slot h a b s r) := by
  have e : (cycle P).length = 1+P.length+1 := by
    unfold cycle
    dsimp only
    rw [lenCat,lenCat,mapLen]
    exact (Nat.add_assoc 1 P.length 1).symm
  unfold Runs
  rw [e]
  exact pull7 (show At (cycle P) 0 (.take 7 (1+P.length+1) 1 (1+P.length+1)) from rfl)
    _ _ _ _ _ _ _ (true::s) _

theorem cycleStep {P : Listing} {h h' : Head} {a b c d s : Bits} {r u t : Bank} {n m : Nat}
    (f : Runs P (slot h a b s r) n (slot h' c d s u))
    (g : Runs (cycle P) (slot h' c d s u) m t) :
    Runs (cycle P) (slot h a b (false::s) r) (1+n+1+m) t := by
  have l := placed (cycle P)
  unfold cycle at l
  dsimp only at l
  have w := placedParts (placedParts l).right
  have v := w.right
  rw [mapLen] at v
  have i := pull7 (show At (cycle P) 0 (.take 7 (1+P.length+1) 1 (1+P.length+1)) from rfl)
    h.x h.y h.tape h.level a b [] (false::s) r
  have j := pull6 (show At (cycle P) (1+P.length) (.take 6 0 0 0) from v 0 _ rfl)
    h'.x h'.y h'.tape h'.level c d [] (s::u)
  exact ((i.join (f.atPC (p:=1) w.left)).join j).join g
#print axioms cycleEnd
#print axioms cycleStep
end SatReview.Gen.Hist.VM.Schedule
