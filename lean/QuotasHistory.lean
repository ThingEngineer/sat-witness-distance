import QuotasAdd
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def step := skipMap ;; Quotas.add
def process := each 4 Quotas.step
theorem steps {d k : Nat} (h : Head) (m : Bits) (xs : List MapData) (n : Nat) (r : Bank)
    (p : (Roster.ticks k).length ≤ d) (l : (putList putMap xs []).length ≤ d) :
    Forge.Walk d 4 Quotas.step xs.length (bank h m (putList putMap xs []) k n r)
      (bank h m [false] k (n+k*xs.length) r) := by
  induction xs generalizing n with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let w := putList putMap xs []
    have f : (putMap x w).length ≤ d := Nat.le_of_succ_le l
    have z := once (Quotas.front h) (putMap x w) (suffix k (more h m n r))
      ((skipOk h k x w (more h m n r) f).next (addOk h m w n r p))
    have t := z.append (ih (n+k) (Nat.le_trans (mapMonotone x w) f))
    rw [Nat.add_comm 1] at t
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (k*xs.length),← Nat.add_assoc]
    exact t
def runCode := Quotas.skip ;; process ;; wipe 7
theorem runOk {d k : Nat} (h : Head) (m : Bits) (v : HistoryState) (r : Bank)
    (p : (Roster.ticks k).length ≤ d) (l : (historyBits v).length ≤ d) :
    Good d runCode (bank h m (historyBits v) k 0 r)
      (Schedule.cell h 0 [] (m::Roster.ticks (k*v.fst.length)::r)) := by
  have u := Nat.le_trans (numberMonotone v.snd (putList putMap v.fst [])) l
  have t := steps h m v.fst 0 r p u
  rw [Nat.zero_add] at t
  have z := Nat.le_trans (listMinimum putMap mapMonotone v.fst []) u
  let y := more h m (k*v.fst.length) r
  have b := Forge.Walk.exit (Quotas.front h) [] (suffix k y) t (Nat.le_of_succ_le z)
  exact (dropOne h k v.snd _ (more h m 0 r) l).next (b.next
    (clearAt [h.x,h.y,h.tape,h.level,[],[],[]] _ y p))
#print axioms steps
#print axioms runOk
end SatReview.Gen.Hist.VM.Quotas
