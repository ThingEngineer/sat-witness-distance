import GroveDevice
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def leaves (js : List Nat) := eachA (fun _ : Nat => special) js
def leafLog (js : List Nat) := eachLog (fun _ : Nat => specialLog) js

theorem leafCons (j i : Nat) (js : List Nat) :
    let a := leaves (j::js) i
    a.next = (leaves js (i+1)).next ∧
    a.value = aux i :: (leaves js (i+1)).value ∧
    (leafLog (j::js) i).gates = [Gate.alloc (liftA (aux i))] ++
      ((leafLog js (i+1)).gates ++ []) := ⟨rfl,rfl,rfl⟩

theorem leafSigns {i d : Nat} (js : List Nat) (h : K (i+js.length) ≤ d) :
    Every positive (leaves js i).value ∧ small d (leaves js i).value := by
  induction js generalizing i with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons j js ih =>
    have hi := Nat.le_trans (kMono (Nat.le_add_right _ _)) h
    have t : i+1+js.length = i+(j::js).length := by
      rw [Nat.succ_add,List.length_cons,Nat.add_succ]
    have b := ih (i:=i+1) (by rw [t]; exact h)
    exact ⟨⟨rfl,b.left⟩,outputShort hi,b.right⟩
#print axioms leafCons
#print axioms leafSigns
end SatReview.Gen.Hist.VM.Canopy
