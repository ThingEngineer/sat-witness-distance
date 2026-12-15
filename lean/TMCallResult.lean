import TMCallRead
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def finishTime (d : Nat) := d+1+(3*d+1+(2*d+1))
theorem finish {c : TapeTM.Table} {d : Nat} {u : Config} {r : Bool × Bits}
    (w : Emulate.Ended returns [[]] r u) (l : VM.mass u.data ≤ d) :
    ∃ t, Route (TMCall.emit c) u (TMCall.finishTime d)
      ⟨(TMCall.emit c).length,r.snd::t⟩ := by
  rw [endEq]
  cases w with
  | fault b x y z w =>
    have e : b.length ≤ d := Nat.le_trans (Nat.le_add_right _ _) l
    exact ⟨_,(erase c (show At (TMCall.emit c) 19 (.take 0 (endPC c) 19 19) from rfl)
      b [x,y,z,w,[]]).weaken (Nat.le_trans (Nat.succ_le_succ e) (Nat.le_add_right _ _))⟩
  | halt v b x y z w =>
    have e : b.length ≤ d := Nat.le_trans (Nat.le_add_right _ _) l
    have t : (readout x).length ≤ d := Nat.le_trans (TMCall.fits x)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) l))
    have a := erase c (show At (TMCall.emit c) 20 (.take 0 21 20 20) from rfl)
      b [Emulate.bits x,y,z,w,[]]
    have f := restore c (spare x) y z w (rev (readout x) []) []
    rw [revLen,List.length_nil,Nat.add_zero,undo] at f
    exact ⟨_,(a.join ((extract c x y z w []).join f)).weaken
      (Nat.add_le_add (Nat.succ_le_succ e) (Nat.add_le_add
        (Nat.succ_le_succ (Nat.mul_le_mul_left 3 t)) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 t))))⟩

def fullTime (n t : Nat) := TMCall.fee n t + TMCall.finishTime (n+(0+(t+0))+TMCall.fee n t)
theorem outputRun (c : TapeTM.Table) (x b : Bits) :
    ∃ r, Runs (TMCall.emit c) [x,[],b,[],[],[]] (fullTime x.length b.length)
      ((TapeTM.compute c b.length (TapeTM.start x) b).snd::r) := by
  cases TMCall.execute c (post c) returns x b with
  | intro u h =>
    cases TMCall.finish (c:=c) h.right (routeMass h.left) with
    | intro r w => exact ⟨r,h.left.join w⟩
#print axioms finish
#print axioms outputRun
end SatReview.Gen.Hist.VM.TMCall
