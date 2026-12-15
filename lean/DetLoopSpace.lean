import DetLoopStorage
namespace SatReview.Gen.Hist.VM.DetLoop
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def room (u : Nat) := (2*(u+Query.storage u)+1)*7+u
def spaceFee : Budget room :=
  together (((Budget.fixed 2).mul (together Budget.size (storageFee Budget.size))).add
    (Budget.fixed 1) |>.mul (Budget.fixed 7)) Budget.size
variable (r : Bank)
theorem suffix {k : Nat} (l : k ≤ count P g) :
    (VM.pack (Steady.rest P g (Roster.ticks k::r))).length ≤ size P g r := by
  let t := Steady.rest P g []
  have a := packedTail (arena [[],putCNF g [],historyBits (startStage (Fitted.base P g))])
    (Steady.rest P g (Roster.ticks (count P g)::r))
  have b : (VM.pack (t++(Roster.ticks k::r))).length ≤
      (VM.pack (t++(Roster.ticks (count P g)::r))).length := by
    rw [packPlus,packPlus]
    exact Nat.add_le_add_left (Rounds.tailLess _ r l (Nat.le_refl _)) _
  exact Nat.le_trans b a
theorem bound (w : Width g) (i k : Nat) (l : k ≤ count P g) :
    Flow.mass (Steady.bank P g (snapshot P m g i) (Roster.ticks k::r)) ≤ room (size P g r) := by
  let u := size P g r
  let bs := arena [[],putCNF g [],historyBits (snapshot P m g i)]
  have y : (putCNF g []).length ≤ u := Flow.field (x:=DetLoop.input P g r) (.tail _ (.head _))
  have a := Nat.le_trans y (Nat.le_add_right u (Query.storage u))
  have b := Nat.le_trans (small P m g r w i) (Nat.le_add_left (Query.storage u) u)
  have h : ∀ x, x ∈ bs → x.length ≤ u+Query.storage u := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro x hx
    cases hx
  exact Nat.le_trans (Series.rooms bs (Steady.rest P g (Roster.ticks k::r)) h)
    (Nat.add_le_add_left (suffix P g r l) _)
#print axioms suffix
#print axioms bound
end SatReview.Gen.Hist.VM.DetLoop
