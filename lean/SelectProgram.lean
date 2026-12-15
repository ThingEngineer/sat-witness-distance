import SelectBoot
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def listing (L : Nat) := connect (connect arrange (selector L)) reportCode
def clock (L : Nat) : Clock := ⟨6+(selectClock L).factor+4,2⟩
def machine (L : Nat) := transducer (listing L) 10 (clock L)

theorem converts (L : Nat) : Converts (listing L) 10 (clock L) (fun y => [choose L y]) := by
  intro y
  have t := ((arrangeRun y).thenRun (selectRun L (solo y) [])).thenRun (reportRun y (choose L y))
  have p := Nat.succ_pos y.length
  have s := atUnit (Nat.le_succ y.length)
  have o := atConst p 1 1
  have a := atPlus (atFactor 2 s) o
  have b := atPlus (atPlus (atPlus s o) o) o
  have z : PolyAt (y.length+1) (selectClock L).factor 2 ((selectClock L).bound y.length) := Nat.le_refl _
  have l : 1 ≤ 2 := by decide
  have u := atPlus (atPlus (atDegree p (atPlus a a) l) z) (atDegree p b l)
  exact ⟨zeros 7,t.grow u⟩

theorem runTotal (L : Nat) (y b : Bits) :
    run (machine L) y b = (true,[choose L y]) :=
  convertsProgram (converts L) y b

theorem physicalFuel (L : Nat) (y : Bits) :
    fuel (machine L) y = (outputClock 10 (clock L)).factor*(y.length+1)^4 := rfl

theorem runExact {N : Nat} (g : CNF N) (L : Nat) (b : Bits) :
    run (machine L) (putCNF g []) b = (true,[vote L N g.length]) := by
  rw [runTotal,chooseExact]

theorem runDecision {N : Nat} (g : CNF N) (q : Chance) (b : Bits) :
    (run (machine (Walsh.sideLength q)) (putCNF g []) b = (true,[true]) ↔ fitsAddress q g) ∧
    (run (machine (Walsh.sideLength q)) (putCNF g []) b = (true,[false]) ↔ ¬ fitsAddress q g) := by
  rw [runExact]
  cases Nat.lt_or_ge N (Walsh.addressBits (Walsh.dimension N g.length) (Walsh.sideLength q)) with
  | inl h =>
    have t : ¬ fitsAddress q g := Nat.not_le_of_gt h
    rw [voteNo _ _ _ t]
    exact ⟨⟨(fun e => by cases e),fun e => False.elim (t e)⟩,⟨fun _ => t,fun _ => rfl⟩⟩
  | inr h =>
    rw [voteYes _ _ _ h]
    exact ⟨⟨fun _ => h,fun _ => rfl⟩,⟨(fun e => by cases e),fun e => False.elim (e h)⟩⟩
#print axioms converts
#print axioms runTotal
#print axioms physicalFuel
#print axioms runExact
#print axioms runDecision
end SatReview.Gen.Hist.VM.Selector
