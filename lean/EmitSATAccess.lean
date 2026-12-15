import EmitSATProbe
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def symbol (a : Args) := (Tableau.stem a.x).get? a.i
def field (a : Args) := Numbered.tag false (symbol a)
def scan := connect (connect (Schedule.cycle EmitSAT.skip) probe) (Query.transfer 2 1)
def cost (i : Nat) := loopCost 2 i+5+(2*i+1)

theorem access (a : Args) (z s : Bits) (r : Bank) :
    Runs EmitSAT.scan (bank a z 0 (Schedule.counter a.i s) r) (EmitSAT.cost a.i)
      (bank a z (EmitSAT.field a) s r) := by
  cases walk z (Tableau.stem a.x) [] s (fields a r) a.i with
  | intro u h =>
    cases h with
    | intro v e =>
      have t := test z u v s (fields a r)
      rw [e.right.left] at t
      have w := back z u v s (EmitSAT.field a) (fields a r)
      rw [e.left] at w
      have l := e.right.right.left
      rw [List.length_nil,Nat.zero_add] at l
      exact (e.right.right.right.thenRun t).thenRun (Runs.grow w
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)))

theorem tagSize (a : Tableau.Letter) : Numbered.tag false a ≤ 3 := by
  cases a with
  | none => exact (by decide : 1 ≤ 3)
  | some v => cases v <;> decide

def readTag : Expr EmitSAT.field :=
  ⟨connect (connect cellIndex.listing saveCount) EmitSAT.scan,_,
    (cellIndex.cost.add cellSize.stashFee).add
      ((((Fee.fixed 2).loop cellSize).add (Fee.fixed 5)).add (cellSize.linear 2)),
    (Fee.fixed 3).less (fun _ => tagSize _),
    fun a z s r => ((cellIndex.run a z s r).thenRun
      (saveCountRun (UnaryCalc.head a z) _ s (fields a r))).thenRun (access a z s r)⟩

def symbolKey : Address (fun a => .cell 0 false a.i (symbol a)) :=
  (Expr.const 0).pair (cellIndex.pair readTag)
#print axioms access
#print axioms tagSize
end SatReview.Gen.Hist.VM.EmitSAT
