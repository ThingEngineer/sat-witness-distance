import PaddedSearch
namespace SatReview.Gen.Hist.Iso
open Names
-- A fair-tape reduction on width-three formulas. The Clock measures tape length only.
def tapeClock (q : Chance) (m : Program) := (tapePolynomial q m).clock

def solveWith (q : Chance) (m : Program) {n : Nat} (g : CNF n) :=
  padded (search q m g) ((tapeClock q m).bound (putCNF g []).length)

theorem paddedSuccess {q : Chance} {m : Program} (ok : trusted q m)
    {n : Nat} {g : CNF n} (w : Width g) (s : Has g) :
    let a := solveWith q m g
    tapes a.cost < 2*wins a.cost a.run :=
  paddedRate (tapeBound q m g)
    (halfSuccess (r:=search q m g) (searchFailure ok w s))

theorem randomizedIsolation {q : Chance} (h : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ n (g : CNF n),
      let a := solveWith q m g
      let t := (tapeClock q m).bound (putCNF g []).length
      (search q m g).cost ≤ t ∧
      (∀ b v, a.run b = some v → Sat g v) ∧
      (∀ b, decision a b → Has g) ∧
      (Width g → Has g →
        128^16 * misses (search q m g) ≤ 113^16 * tapes (search q m g).cost ∧
        AtLeast 1 2 t (fun b => ∃ v, a.run b = some v) ∧
        AtLeast 1 2 t (decision a)) := by
  cases Walsh.uniformRecovery h with
  | intro m u =>
    refine ⟨m,u.left,?_⟩
    intro n g a t
    have f : trusted q m := u.right
    have s : safe g a := paddedSafe (searchSafe q m g) t
    refine ⟨tapeBound q m g,s,decisionSafe s,?_⟩
    intro w p
    have v := paddedSuccess f w p
    exact ⟨searchFailure f w p,asChance a v,decisionLaw a v⟩
#print axioms paddedSuccess
#print axioms randomizedIsolation
end SatReview.Gen.Hist.Iso
