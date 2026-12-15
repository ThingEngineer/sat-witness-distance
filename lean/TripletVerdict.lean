import TripletLabels
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def collisions (k : Nat) (xs : List Nat) := Walsh.blocked k xs.length (Walsh.readCodes xs)
theorem verdict (k t : Nat) (xs : List Nat) :
    accepts k t (0::xs) = true ↔ collisions k xs t = 0 := by
  apply Iff.trans (cleanA _ _ _ _ _)
  constructor
  · intro h
    apply Triplet.zero
    intro a ha
    apply Triplet.zero
    intro b hb
    apply Triplet.zero
    intro c hc
    exact noHit _ _ (Ne.symm (h.right _ (label xs a (Nat.le_of_lt_succ ha))
      _ (label xs b (Nat.le_of_lt_succ hb)) _ (label xs c (Nat.le_of_lt_succ hc))))
  · intro h
    refine ⟨rfl,?_⟩
    intro a ha b hb c hc
    cases cover xs a ha with
    | intro i x =>
      cases cover xs b hb with
      | intro j y =>
        cases cover xs c hc with
        | intro l z =>
          rw [← x.right,← y.right,← z.right]
          exact Walsh.unblocked h i j l x.left y.left z.left
def machine : Piece := ⟨Triplet.code.code,Forge.price Triplet.code⟩
def input (k t : Nat) (xs : List Nat) (r : Bank) :=
  base true (Direct.word k t) [] (Character.codes k (0::xs)) r
def output (k t : Nat) (xs : List Nat) (r : Bank) :=
  base (accepts k t (0::xs)) (Direct.word k t) [] (Character.codes k (0::xs)) r
theorem generated (k t : Nat) (xs : List Nat) (r : Bank) (p : t < 2^k) :
    Executes machine (Triplet.input k t xs r) (Triplet.output k t xs r) := by
  let x := Triplet.input k t xs r
  have l : (Direct.word k t).length ≤ Flow.mass x := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [Direct.word,serializeLength] at l
  have b : (Character.codes k (0::xs)).length ≤ Flow.mass x := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact Flow.charge (p:=Triplet.code) (codeOk _ r l p b)
theorem exact (k t : Nat) (xs : List Nat) (r : Bank) (p : t < 2^k) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Triplet.input k t xs r))) coins =
      (true,VM.pack (arena (Triplet.output k t xs r))) :=
  Flow.execute (generated k t xs r p) coins
#print axioms verdict
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Triplet
