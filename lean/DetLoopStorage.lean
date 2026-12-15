import DetLoopBound
namespace SatReview.Gen.Hist.VM.DetLoop
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def input (r : Bank) := bank P g (startStage (Fitted.base P g)) (Roster.ticks (count P g)::r)
def size (r : Bank) := Flow.mass (DetLoop.input P g r)
variable (r : Bank)
theorem fits :
    (Fitted.base P g).n ≤ size P g r ∧ 2^(Fitted.base P g).r ≤ size P g r ∧
    count P g ≤ size P g r := by
  have f : (putCNF (Fitted.source P g) []).length ≤ size P g r := by
    apply Flow.field (x:=DetLoop.input P g r)
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
  have u : (Roster.ticks (2^(Fitted.base P g).r)).length ≤ size P g r := by
    apply Flow.field (x:=DetLoop.input P g r)
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))))))))))
  have t : (Roster.ticks (count P g)).length ≤ size P g r := by
    apply Flow.field (x:=DetLoop.input P g r)
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))))))))))))
  exact ⟨Nat.le_trans (declaredBound _ _) f,Character.marks u,Character.marks t⟩
theorem small (w : Width g) (i : Nat) :
    (historyBits (snapshot P m g i)).length ≤ Query.storage (size P g r) := by
  let D := size P g r
  have a := DetLoop.fits P g r
  have h := reachedAt P m g i
  have l := Nat.le_trans (Nat.le_of_lt (Fitted.small P g w h)) a.right.right
  have e := listMaximum putMap (mapCap D) (snapshot P m g i).fst []
    (storedAt P m g w a.left a.right.left i)
  have k := Nat.le_trans e (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
  have b := Nat.le_trans (shrinks P m g w h) (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) a.left)
  exact Nat.le_trans (putBound b _) (Nat.add_le_add_left k _)
#print axioms fits
#print axioms small
end SatReview.Gen.Hist.VM.DetLoop
